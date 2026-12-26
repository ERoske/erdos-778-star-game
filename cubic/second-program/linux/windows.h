// The second program was written for Windows. With "g++ -I linux" this file and intrin.h stand in for the few Windows functions it uses.
#pragma once
#include <cstdint>
#include <time.h>
typedef uint32_t DWORD;
#define BELOW_NORMAL_PRIORITY_CLASS 0
static inline int GetCurrentProcess() { return 0; }
static inline int SetPriorityClass(int, int) { return 1; }
static inline DWORD GetTickCount() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (DWORD)(t.tv_sec * 1000ull + t.tv_nsec / 1000000); }
