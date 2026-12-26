#!/bin/bash
# The star game for every opening with 14 to 30 dots, with the second program.
# usage: bash openings.sh LISTS PROCESSES      (LISTS as written by sind5; pnstar has to be in the current folder)
set -e
mkdir -p parts
for n in 14 16 18 20 22 24 26 28 30; do
  grep "^$n " "$1" > "parts/$n.txt"
  split -n r/12 -d "parts/$n.txt" "parts/$n-"
done
ls parts | grep -E '^[0-9]+-[0-9]+$' | xargs -P "$2" -I{} bash -c 'n={}; ./pnstar parts/{} ${n%%-*} 21 100000000 20000 > parts/{}.log'
for n in 14 16 18 20 22 24 26 28 30; do
  cat parts/$n-*.log | grep "pairs, Bob" | sed 's/[:,]//g' |
    awk -v n=$n -v all=$(wc -l < parts/$n.txt) '{ p += $2; bob += $5; alice += $7; open += $9 }
      END { printf "n = %d: %d openings, solved %d: Bob wins %d, Alice wins %d, not decided %d\n", n, all, p, bob, alice, open; exit !(p == all && bob == all) }'
done
