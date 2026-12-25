#!/usr/bin/env bash
# Verify all connected graphs on n vertices, split into `mod` slices run in parallel.
# Resumable: finished slices are skipped. To share work with another machine, give each
# machine a different slice range and copy results/ back afterwards.
#
#   ./run.sh 10                 # all slices, all cores
#   ./run.sh 10 512 16 0 255    # n, slices, jobs, first slice, last slice
set -euo pipefail
cd "$(dirname "$0")"
n=$1
mod=${2:-512}
jobs=${3:-$(nproc)}
first=${4:-0}
last=${5:-$((mod - 1))}
out=results/n$n
mkdir -p "$out"
slow=${SLOW:-500}   # log graphs needing at least this many search nodes
bin=$PWD/target/release/gallai
[ -x "$bin" ] || { echo "missing $bin: run 'cargo build --release' first" >&2; exit 1; }
command -v geng >/dev/null || { echo "geng not found: install nauty (nix shell nixpkgs#nauty)" >&2; exit 1; }
# Per-graph records (4 bytes each, geng order) go to $out/{slice}.rec. Graphs are not stored:
# `geng -cq n slice/mod` with nauty 2.9.3 regenerates the same graphs in the same order.
seq "$first" "$last" | xargs -P "$jobs" -I{} sh -c \
  "[ -s $out/{}.txt ] || { geng -cq $n {}/$mod | $bin verify --beats --stats --slow $slow --records $out/{}.rec > $out/{}.tmp && mv $out/{}.tmp $out/{}.txt; }"
# aggregate
cat "$out"/*.txt | awk -F'\t' '
  $1=="SUMMARY" { for (i=2;i<=NF;i++) { split($i,kv,"="); if (kv[1]!="maxg6") s[kv[1]]+=kv[2] } ; files++ }
  $1 ~ /FAIL/ { print }
  END { printf "slices=%d graphs=%d ok=%d semi=%d fail=%d nodes=%d\n", files, s["graphs"], s["ok"], s["semi"], s["fail"], s["nodes"] }'
