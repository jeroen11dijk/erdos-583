#!/usr/bin/env bash
# Large-graph probes, 2026-11-23. One job per generated graph, run in parallel; results in
# results/probe/<family>.tsv (columns: see probe_mode in src/main.rs). Resumable per job.
set -euo pipefail
cd "$(dirname "$0")"
bin=$PWD/../target-wide/release/gallai
out=$PWD/../results/probe
mkdir -p "$out/jobs"
jobs=${JOBS:-12}
{
  # near-cliques K_{2k+1} minus k edges: where does the exhaustive search stop coping?
  for k in $(seq 10 2 40); do for shape in random star triangle; do for s in 1 2 3; do
    echo "nearclique $s $k $shape|--cap 300000000"; done; done; done
  # hanging-cycle trees (part 3, scaled up)
  for h in 5 10 15 20 30; do for c in 1 2 3 4; do for lens in 3 4 3,4,5 3,6; do for s in 1 2 3; do
    echo "hanging $s $h $c $lens|--cap 20000000"; done; done; done; done
  # Eulerian: unions of edge-disjoint triangles
  for n in 30 45 60 80 100 120; do for d in 6 10 14 20; do for s in 1 2 3; do
    echo "tri $s $n $d|--cap 20000000"; done; done; done
  # Eulerian: 2c-regular unions of Hamiltonian cycles
  for n in 30 45 60 80 100 120; do for c in 3 4 6 8; do for s in 1 2 3; do
    echo "hamcyc $s $n $c|--cap 20000000"; done; done; done
} > "$out/joblist"
while IFS= read -r job; do echo "$job"; done < "$out/joblist" | xargs -P "$jobs" -d '\n' -I{} sh -c '
  spec="{}"; g="${spec%%|*}"; opts="${spec#*|}"; id=$(echo "$g" | tr " ," "__")
  f='"$out"'/jobs/$id.tsv
  [ -s "$f" ] || { python3 -I gen.py $g | '"$bin"' probe $opts > "$f.tmp" && mv "$f.tmp" "$f"; }'
for fam in nearclique hanging tri hamcyc; do cat "$out"/jobs/${fam}_*.tsv > "$out/$fam.tsv" 2>/dev/null || true; done
echo done > "$out/DONE"
