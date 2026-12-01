#!/usr/bin/env bash
# Experiment 1 (2026-11-23): Walecki labellings of trees.
# Part 1: every tree with k <= KTREE edges (nauty gentreeg), local search + exact fallback.
# Part 2: random trees of 8 families, k up to 2000, greedy success rate (trees.py).
# Output: out-trees/all/k<k>.txt (NONE lines + COUNT), out-trees/greedy/<fam>-<k>.tsv,
# out-trees/SUMMARY. Resumable per job.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-10}
ktree=${KTREE:-20}
mkdir -p out-trees/all out-trees/greedy
{
  for k in $(seq "$ktree" -1 2); do echo "all $k"; done
  for k in 2000 1000 500 200 100 50 20; do
    for fam in prufer recursive caterpillar spider binary doublestar hubs path; do echo "greedy $fam $k"; done
  done
} | xargs -P "$jobs" -L1 sh -c '
  if [ "$0" = all ]; then
    f=out-trees/all/k$1.txt
    [ -e "$f" ] || { gentreeg -q $(($1 + 1)) | copyg -gq | python3 -I label.py --quiet > "$f.tmp" && mv "$f.tmp" "$f"; }
  else
    f=out-trees/greedy/$1-$2.tsv
    [ -e "$f" ] || { python3 trees.py $1 $2 20 200 1 > "$f.tmp" && mv "$f.tmp" "$f"; }
  fi'
{
  for f in out-trees/all/k*.txt; do
    k=${f##*/k}; k=${k%.txt}
    awk -v k="$k" '$1 == "COUNT" {print "all trees k=" k " graphs=" $2 " none=" $3} $3 == "NONE" {print "NONE k=" k " " $1}' "$f"
  done | sort -t= -k2 -n
  echo "family k trees greedy_rate_mean min_rate local NONE"
  for f in out-trees/greedy/*.tsv; do
    awk -F'\t' '{split($5, r, "/"); x = r[1] / r[2]; s += x; if (NR == 1 || x < mn) mn = x; t++;
      if ($7 == "local") l++; if ($7 == "NONE") z++}
      END {printf "%s %s %d %.3f %.3f %d %d\n", $2, $3, t, s / t, mn, l, z}' "$f"
  done | sort -k1,1 -k2,2n
} > out-trees/SUMMARY
echo done >> out-trees/SUMMARY
