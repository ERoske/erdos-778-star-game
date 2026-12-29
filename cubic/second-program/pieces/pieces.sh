#!/bin/bash
# pieces.sh PAIRS THREADS - the second program for Sections 9 and 10 of Star-game-cubic-graphs.pdf, written separately from
# cubic_pieces.cpp and cubic_swap.cpp. Run it in this folder after compiling the six .cpp files. PAIRS = ../../fail-lists.txt
# parts.txt is a list of the 1,438 parts that a third program made; same_parts.py compares it with the output of cubic_pieces.
set -e
T=$2; X=""; [ -x ./attacks.exe ] && X=.exe
cp "$1" fail.txt
python3 filter.py 2>/dev/null || python filter.py    # 211 parts in F, 212 in F' (this program also keeps 19 that cannot occur)
./attacks$X A $T 8 listA.txt | tail -1               # Case A2: 430 without attack, none with two lines replaced
./attacks$X B $T 8 listB.txt | tail -1               # Case B1: 1,146 and 68, none with two lines replaced
./games$X $T 1 games.txt listA.txt listB.txt | tail -1    # Bob wins all 1,644 star games
./small$X 9 $T                                       # Lemma 9 (e)
./small$X 1 $T                                       # Cases A3, B1 with three parallel edges, B2
./safe$X                                             # Case C
./compare_attack$X $T 100000000 6,4 hang.txt         # Lemma 8
./compare_attack$X $T 100000000 6,4 f0.txt           # Lemma 9 (a)
./compare$X b $T 1000 4,0 f0.txt                     # Lemma 9 (d) (the last part, 4,0, is the diamond)
./compare$X a $T 1000 4,0 f0.txt                     # Lemma 9 (c)
./compare$X 7 $T 1000 4,0 f0.txt                     # Lemma 9 (b)
