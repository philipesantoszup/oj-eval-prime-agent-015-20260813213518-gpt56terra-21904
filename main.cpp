#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <string>
#include <unistd.h>
#include <vector>

namespace {
constexpr uint32_t BUCKETS = 262144;       // Kept on disk, never resident in RAM.
constexpr uint32_t VERSION = 1;
constexpr char DB_NAME[] = "file_storage.db";

#pragma pack(push, 1)
struct Header {
    char magic[8];
    uint32_t version;
    uint32_t buckets;
    uint64_t allocated; // Number of record slots ever appended.
    uint64_t free_head; // Slot number, zero denotes none.
    uint64_t seed;
};
struct Record {
    uint64_t next;      // Bucket link while live, free-list link while deleted.
    int32_t value;
    uint8_t length;
    char key[64];
};
#pragma pack(pop)
static_assert(sizeof(Header) == 40);
static_assert(sizeof(Record) == 77);

class Database {
    int fd_ = -1;
    Header h_{};

    static bool all_io(ssize_t got, size_t want) { return got == static_cast<ssize_t>(want); }
    off_t bucket_pos(uint32_t b) const { return sizeof(Header) + static_cast<off_t>(b) * sizeof(uint64_t); }
    off_t record_pos(uint64_t slot) const {
        return sizeof(Header) + static_cast<off_t>(h_.buckets) * sizeof(uint64_t)
               + static_cast<off_t>(slot - 1) * sizeof(Record);
    }
    void read_bucket(uint32_t b, uint64_t &v) const {
        if (!all_io(pread(fd_, &v, sizeof(v), bucket_pos(b)), sizeof(v))) std::abort();
    }
    void write_bucket(uint32_t b, uint64_t v) const {
        if (!all_io(pwrite(fd_, &v, sizeof(v), bucket_pos(b)), sizeof(v))) std::abort();
    }
    void read_record(uint64_t slot, Record &r) const {
        if (!all_io(pread(fd_, &r, sizeof(r), record_pos(slot)), sizeof(r))) std::abort();
    }
    void write_record(uint64_t slot, const Record &r) const {
        if (!all_io(pwrite(fd_, &r, sizeof(r), record_pos(slot)), sizeof(r))) std::abort();
    }
    void write_header() const {
        if (!all_io(pwrite(fd_, &h_, sizeof(h_), 0), sizeof(h_))) std::abort();
    }

    // A keyed 64-bit hash makes deliberately making a giant collision chain impractical.
    uint64_t hash(const std::string &s) const {
        uint64_t x = h_.seed ^ (0x9e3779b97f4a7c15ULL + s.size());
        for (unsigned char c : s) {
            x ^= c;
            x *= 0x100000001b3ULL;
            x ^= x >> 29;
            x *= 0xbf58476d1ce4e5b9ULL;
        }
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        return x ^ (x >> 31);
    }
    uint32_t bucket(const std::string &s) const { return static_cast<uint32_t>(hash(s) & (BUCKETS - 1)); }
    static bool same_key(const Record &r, const std::string &s) {
        return r.length == s.size() && std::memcmp(r.key, s.data(), s.size()) == 0;
    }

public:
    Database() {
        fd_ = open(DB_NAME, O_RDWR | O_CREAT, 0600);
        if (fd_ < 0) std::abort();
        Header old{};
        bool valid = all_io(pread(fd_, &old, sizeof(old), 0), sizeof(old)) &&
                     std::memcmp(old.magic, "FSDBv001", 8) == 0 &&
                     old.version == VERSION && old.buckets == BUCKETS;
        if (valid) {
            h_ = old;
            return;
        }
        if (ftruncate(fd_, 0) != 0) std::abort();
        std::memcpy(h_.magic, "FSDBv001", 8);
        h_.version = VERSION;
        h_.buckets = BUCKETS;
        h_.allocated = h_.free_head = 0;
        uint64_t entropy = static_cast<uint64_t>(std::chrono::high_resolution_clock::now().time_since_epoch().count());
        entropy ^= static_cast<uint64_t>(getpid()) * 0xd6e8feb86659fd93ULL;
        h_.seed = entropy ? entropy : 0x71f9c2b4d5e60813ULL;
        write_header();
        // A truncate creates the zero-filled bucket table without allocating a RAM buffer.
        if (ftruncate(fd_, sizeof(Header) + static_cast<off_t>(BUCKETS) * sizeof(uint64_t)) != 0) std::abort();
    }
    ~Database() { if (fd_ >= 0) close(fd_); }

    void insert(const std::string &key, int value) {
        uint32_t b = bucket(key);
        uint64_t cur;
        read_bucket(b, cur);
        // The input promises no duplicate pair, but retaining this check makes restarts safe.
        for (uint64_t p = cur; p; ) {
            Record r; read_record(p, r);
            if (r.value == value && same_key(r, key)) return;
            p = r.next;
        }
        uint64_t slot;
        if (h_.free_head) {
            slot = h_.free_head;
            Record free_record; read_record(slot, free_record);
            h_.free_head = free_record.next;
        } else {
            slot = ++h_.allocated;
        }
        Record r{};
        r.next = cur;
        r.value = value;
        r.length = static_cast<uint8_t>(key.size());
        std::memcpy(r.key, key.data(), key.size());
        write_record(slot, r);
        write_bucket(b, slot);
        write_header();
    }

    void erase(const std::string &key, int value) {
        uint32_t b = bucket(key);
        uint64_t cur, previous = 0;
        read_bucket(b, cur);
        while (cur) {
            Record r; read_record(cur, r);
            if (r.value == value && same_key(r, key)) {
                if (previous) {
                    Record pr; read_record(previous, pr);
                    pr.next = r.next;
                    write_record(previous, pr);
                } else {
                    write_bucket(b, r.next);
                }
                r.next = h_.free_head;
                h_.free_head = cur;
                write_record(cur, r);
                write_header();
                return;
            }
            previous = cur;
            cur = r.next;
        }
    }

    void find(const std::string &key) const {
        std::vector<int> values;
        uint64_t cur; read_bucket(bucket(key), cur);
        while (cur) {
            Record r; read_record(cur, r);
            if (same_key(r, key)) values.push_back(r.value);
            cur = r.next;
        }
        if (values.empty()) {
            std::cout << "null\n";
            return;
        }
        std::sort(values.begin(), values.end());
        for (size_t i = 0; i < values.size(); ++i) {
            if (i) std::cout << ' ';
            std::cout << values[i];
        }
        std::cout << '\n';
    }
};
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Database db;
    int n;
    if (!(std::cin >> n)) return 0;
    std::string op, key;
    for (int i = 0; i < n; ++i) {
        std::cin >> op >> key;
        if (op == "find") {
            db.find(key);
        } else {
            int value; std::cin >> value;
            if (op == "insert") db.insert(key, value);
            else db.erase(key, value);
        }
    }
    return 0;
}
