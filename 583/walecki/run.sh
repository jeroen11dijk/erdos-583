#!/usr/bin/env bash
# Experiment A (2026-11-23): does every graph F with k edges (no isolated vertices) have a
# Walecki labelling? One job per (k, n = vertices of F), in parallel; resumable per job.
# Usage: ./run.sh KMIN KMAX [JOBS]   Output: out/k<k>/n<n>.txt, out/SUMMARY
set -euo pipefail
cd "$(dirname "$0")"
kmin=$1 kmax=$2 jobs=${3:-12}
for k in $(seq "$kmin" "$kmax"); do
  mkdir -p "out/k$k"
  # largest n first: those have the most graphs
  for n in $(seq $((2 * k)) -1 2); do echo "$k $n"; done
done | xargs -P "$jobs" -L1 sh -c '
  f=out/k$0/n$1.txt
  [ -e "$f" ] || { geng -q -d1 $1 $0:$0 | python3 -I label.py --quiet > "$f.tmp" && mv "$f.tmp" "$f"; }'
# job files hold either full output (k <= 14, first run) or NONE lines plus a COUNT line (--quiet)
for k in $(seq "$kmin" "$kmax"); do
  cat out/k$k/n*.txt | awk -v k="$k" '$1 == "COUNT" {t += $2; next} {t++; if ($3 == "NONE") {f++; print "k=" k " NONE " $1}}
    END {print "k=" k " graphs=" t " none=" f + 0}'
done >> out/SUMMARY
echo done >> out/SUMMARY
