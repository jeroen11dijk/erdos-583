#!/usr/bin/env bash
# Verify all connected Eulerian graphs (every degree even) on n vertices.
# Generated as: every graph H on n-1 vertices (geng, not only connected) + one vertex joined to
# the odd vertices of H (`gallai euler`). Validated against `geng -c | pickg -E` for n = 5..10
# (identical sets after canonical labelling). Some graphs appear more than once.
# Resumable: finished slices are skipped.
#
#   ./run-euler.sh 12              # all 256 slices
#   ./run-euler.sh 13 4096 16 0 99 # n, slices, jobs, first, last
set -euo pipefail
cd "$(dirname "$0")"
n=$1
mod=${2:-256}
jobs=${3:-$(nproc)}
first=${4:-0}
last=${5:-$((mod - 1))}
out=results/euler$n
mkdir -p "$out"
bin=$PWD/target/release/gallai
[ -x "$bin" ] || { echo "missing $bin: run 'cargo build --release' first" >&2; exit 1; }
command -v geng >/dev/null || { echo "geng not found: install nauty (nix shell nixpkgs#nauty)" >&2; exit 1; }
m=$((n - 1))
seq "$first" "$last" | xargs -P "$jobs" -I{} sh -c \
  "[ -s $out/{}.txt ] || { geng -q $m {}/$mod | $bin euler 2>$out/{}.gen | $bin verify --beats > $out/{}.tmp && mv $out/{}.tmp $out/{}.txt; }"
cat "$out"/*.txt | awk -F'\t' '
  $1=="SUMMARY" { for (i=2;i<=NF;i++) { split($i,kv,"="); if (kv[1]!="maxg6") s[kv[1]]+=kv[2] } ; files++ }
  $1 ~ /FAIL/ { print }
  END { printf "n='"$n"' slices=%d graphs=%d ok=%d semi=%d fail=%d beats=%d undecided=%d\n", files, s["graphs"], s["ok"], s["semi"], s["fail"], s["beats"], s["undecided"] }' | tee "$out/SUMMARY"
