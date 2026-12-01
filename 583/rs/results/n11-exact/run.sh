#!/usr/bin/env bash
# Exact path number for every n = 11 graph that beat counting (or was undecided)
# in the main run. Input: input.tsv (kind <TAB> graph6), built from ../n11/*.txt.
# Output: part-XX.out with "g6 <TAB> m <TAB> p" lines plus HIST/SUMMARY, one per chunk.
set -euo pipefail
cd "$(dirname "$0")"
bin=../../target/release/gallai
cut -f2 input.tsv > all.g6
split -n r/16 -d all.g6 chunk-
for c in chunk-??; do
  "$bin" exact --stats < "$c" > "part-${c#chunk-}.out" &
done
wait
rm chunk-?? all.g6
echo done > DONE
