#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <string>
#include <unistd.h>
#include <vector>

namespace {
// All indexes and data live in this one file.  The program holds only paths
// currently being followed, rather than an in-memory copy of the database.
constexpr uint32_t BUCKETS = 131072;
constexpr uint32_t VERSION = 2;
constexpr char DB_NAME[] = "file_storage.db";
#pragma pack(push, 1)
struct Header {
    char magic[8];
    uint32_t version, buckets;
    uint64_t allocated, free_head, seed;
};
// The same fixed-size disk slot is either a hash-table key entry or a treap
// node.  For a key entry: next is the hash link and left is its value-tree root.
// For a tree node: left/right are children and value is its value.
struct Slot {
    uint64_t next, left, right;
    int32_t value;
    uint8_t length;
    char key[64];
};
#pragma pack(pop)
static_assert(sizeof(Header) == 40);
static_assert(sizeof(Slot) == 93);

class Database {
    int fd_;
    Header h_{};
    struct CacheEntry { uint64_t slot = 0; Slot data{}; bool dirty = false; };
    // Direct-mapped cache: a bounded memory acceleration for repeatedly used
    // tree ancestors; it never represents the whole database.
    mutable std::array<CacheEntry, 4096> cache_{};
    static uint64_t cache_hash(uint64_t x) {
        x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
        return x;
    }
    CacheEntry &cached(uint64_t x) const {
        CacheEntry &e = cache_[cache_hash(x) & (cache_.size() - 1)];
        if (e.slot != x) {
            if (e.slot && e.dirty && !ok(pwrite(fd_, &e.data, sizeof e.data, slot_at(e.slot)), sizeof e.data)) std::abort();
            if (!ok(pread(fd_, &e.data, sizeof e.data, slot_at(x)), sizeof e.data)) std::abort();
            e.slot = x; e.dirty = false;
        }
        return e;
    }
    CacheEntry &write_cached(uint64_t x) const {
        CacheEntry &e = cache_[cache_hash(x) & (cache_.size() - 1)];
        if (e.slot != x) {
            if (e.slot && e.dirty && !ok(pwrite(fd_, &e.data, sizeof e.data, slot_at(e.slot)), sizeof e.data)) std::abort();
            e.slot = x; e.dirty = false;
        }
        return e;
    }
    void flush_cache() const {
        for (CacheEntry &e : cache_) if (e.slot && e.dirty) {
            if (!ok(pwrite(fd_, &e.data, sizeof e.data, slot_at(e.slot)), sizeof e.data)) std::abort();
            e.dirty = false;
        }
    }
    static bool ok(ssize_t x, size_t n) { return x == static_cast<ssize_t>(n); }
    off_t bucket_at(uint32_t b) const { return sizeof(Header) + static_cast<off_t>(b) * 8; }
    off_t slot_at(uint64_t x) const { return sizeof(Header) + static_cast<off_t>(h_.buckets) * 8 + static_cast<off_t>(x - 1) * sizeof(Slot); }
    void get_slot(uint64_t x, Slot &s) const { s = cached(x).data; }
    void put_slot(uint64_t x, const Slot &s) const { CacheEntry &e = write_cached(x); e.data = s; e.dirty = true; }
    void get_bucket(uint32_t b, uint64_t &x) const { if (!ok(pread(fd_, &x, 8, bucket_at(b)), 8)) std::abort(); }
    void put_bucket(uint32_t b, uint64_t x) const { if (!ok(pwrite(fd_, &x, 8, bucket_at(b)), 8)) std::abort(); }
    void put_header() const { if (!ok(pwrite(fd_, &h_, sizeof h_, 0), sizeof h_)) std::abort(); }
    uint64_t hash(const std::string &s) const {
        uint64_t x = h_.seed ^ (0x9e3779b97f4a7c15ULL + s.size());
        for (unsigned char c : s) { x ^= c; x *= 0x100000001b3ULL; x ^= x >> 29; x *= 0xbf58476d1ce4e5b9ULL; }
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27;
        return x ^ (x >> 31);
    }
    static uint64_t mix(uint64_t x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    static bool same(const Slot &s, const std::string &key) { return s.length == key.size() && !std::memcmp(s.key, key.data(), key.size()); }
    uint64_t take_slot() {
        if (h_.free_head) { uint64_t x = h_.free_head; Slot s; get_slot(x, s); h_.free_head = s.next; return x; }
        return ++h_.allocated;
    }
    void release_slot(uint64_t x) {
        Slot s{}; s.next = h_.free_head; h_.free_head = x; put_slot(x, s);
    }
    uint64_t priority(uint64_t kh, int value) const { return mix(kh ^ (uint64_t(uint32_t(value)) * 0x9e3779b97f4a7c15ULL)); }
    // Split a tree into values below v and values above v.  v itself is known
    // absent when this is called.
    void split(uint64_t root, int v, uint64_t &a, uint64_t &b) {
        if (!root) { a = b = 0; return; }
        Slot s; get_slot(root, s);
        if (s.value < v) { a = root; split(s.right, v, s.right, b); put_slot(root, s); }
        else { b = root; split(s.left, v, a, s.left); put_slot(root, s); }
    }
    uint64_t merge(uint64_t a, uint64_t b, uint64_t kh) {
        if (!a) return b;
        if (!b) return a;
        Slot x, y; get_slot(a, x); get_slot(b, y);
        if (priority(kh, x.value) > priority(kh, y.value)) { x.right = merge(x.right, b, kh); put_slot(a, x); return a; }
        y.left = merge(a, y.left, kh); put_slot(b, y); return b;
    }
    uint64_t insert_tree(uint64_t root, uint64_t node, uint64_t kh) {
        if (!root) return node;
        Slot r, n; get_slot(root, r); get_slot(node, n);
        if (priority(kh, n.value) > priority(kh, r.value)) {
            split(root, n.value, n.left, n.right); put_slot(node, n); return node;
        }
        if (n.value < r.value) r.left = insert_tree(r.left, node, kh);
        else r.right = insert_tree(r.right, node, kh);
        put_slot(root, r); return root;
    }
    uint64_t erase_tree(uint64_t root, int value, uint64_t kh, bool &found) {
        if (!root) return 0;
        Slot r; get_slot(root, r);
        if (r.value == value) { found = true; uint64_t answer = merge(r.left, r.right, kh); release_slot(root); return answer; }
        if (value < r.value) r.left = erase_tree(r.left, value, kh, found);
        else r.right = erase_tree(r.right, value, kh, found);
        put_slot(root, r); return root;
    }
    bool contains(uint64_t root, int value) const {
        while (root) { Slot s; get_slot(root, s); if (s.value == value) return true; root = value < s.value ? s.left : s.right; }
        return false;
    }
    uint64_t lookup(const std::string &key, uint64_t kh) const {
        uint64_t p; get_bucket(uint32_t(kh & (BUCKETS - 1)), p);
        while (p) { Slot s; get_slot(p, s); if (same(s, key)) return p; p = s.next; }
        return 0;
    }
    uint64_t get_or_create(const std::string &key, uint64_t kh) {
        if (uint64_t p = lookup(key, kh)) return p;
        uint32_t b = uint32_t(kh & (BUCKETS - 1)); uint64_t old; get_bucket(b, old);
        uint64_t p = take_slot(); Slot s{}; s.next = old; s.length = uint8_t(key.size()); std::memcpy(s.key, key.data(), key.size());
        put_slot(p, s); put_bucket(b, p); return p;
    }
public:
    Database() {
        fd_ = open(DB_NAME, O_RDWR | O_CREAT, 0600); if (fd_ < 0) std::abort();
        Header old{};
        if (ok(pread(fd_, &old, sizeof old, 0), sizeof old) && !std::memcmp(old.magic, "FSDBv002", 8) && old.version == VERSION && old.buckets == BUCKETS) { h_ = old; return; }
        if (ftruncate(fd_, 0)) std::abort();
        std::memcpy(h_.magic, "FSDBv002", 8); h_.version = VERSION; h_.buckets = BUCKETS;
        uint64_t e = uint64_t(std::chrono::high_resolution_clock::now().time_since_epoch().count()) ^ (uint64_t(getpid()) << 32);
        h_.seed = mix(e); put_header();
        if (ftruncate(fd_, sizeof(Header) + static_cast<off_t>(BUCKETS) * 8)) std::abort();
    }
    ~Database() { flush_cache(); put_header(); close(fd_); }
    void insert(const std::string &key, int value) {
        uint64_t kh = hash(key), p = get_or_create(key, kh); Slot entry; get_slot(p, entry);
        if (contains(entry.left, value)) return;
        uint64_t node = take_slot(); Slot s{}; s.value = value; put_slot(node, s);
        entry.left = insert_tree(entry.left, node, kh); put_slot(p, entry); put_header();
    }
    void erase(const std::string &key, int value) {
        uint64_t kh = hash(key), p = lookup(key, kh); if (!p) return;
        Slot entry; get_slot(p, entry); bool found = false;
        entry.left = erase_tree(entry.left, value, kh, found);
        if (found) { put_slot(p, entry); put_header(); }
    }
    void find(const std::string &key) const {
        uint64_t p = lookup(key, hash(key)); if (!p) { std::cout << "null\n"; return; }
        Slot entry; get_slot(p, entry); if (!entry.left) { std::cout << "null\n"; return; }
        std::vector<uint64_t> stack; stack.reserve(80); uint64_t cur = entry.left; bool first = true;
        while (cur || !stack.empty()) {
            while (cur) { stack.push_back(cur); Slot s; get_slot(cur, s); cur = s.left; }
            cur = stack.back(); stack.pop_back(); Slot s; get_slot(cur, s);
            if (!first) std::cout << ' '; first = false; std::cout << s.value;
            cur = s.right;
        }
        std::cout << '\n';
    }
};
} // namespace
int main() {
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    Database db; int n; if (!(std::cin >> n)) return 0;
    std::string op, key;
    while (n--) { std::cin >> op >> key; if (op == "find") db.find(key); else { int v; std::cin >> v; if (op == "insert") db.insert(key, v); else db.erase(key, v); } }
}
