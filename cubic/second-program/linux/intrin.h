#pragma once
#include <cstdint>
static inline unsigned __popcnt(uint32_t x) { return (unsigned)__builtin_popcount(x); }
static inline uint64_t __popcnt64(uint64_t x) { return (uint64_t)__builtin_popcountll(x); }
static inline unsigned char _BitScanForward(unsigned long* i, uint32_t x) { if (!x) return 0; *i = (unsigned long)__builtin_ctz(x); return 1; }
static inline unsigned char _BitScanForward64(unsigned long* i, uint64_t x) { if (!x) return 0; *i = (unsigned long)__builtin_ctzll(x); return 1; }
