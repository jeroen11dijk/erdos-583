#!/usr/bin/env bash
# Resolve the near-clique probes that the exhaustive search gave up on (status GAVEUP in
# results/probe/nearclique.tsv) with `gallai hampath` (Walecki relabelling, see src/main.rs).
# Graphs are regenerated with gen.py from the (seed, k, shape) in each label, exactly as run.sh
# did. Every split is checked twice: by `check` inside the binary and by check_paths.py.
# Output: results/probe/nearclique-resolved.tsv (+ nearclique-resolved.paths, the certificates,
# and nearclique-gaveup.g6, the regenerated graphs).
# Build: CARGO_TARGET_DIR=target-hampath nix-shell -p cargo rustc --run "cargo build --release"
set -euo pipefail
cd "$(dirname "$0")"
bin=$PWD/../target-hampath/release/gallai
out=$PWD/../results/probe
grep -P '\tGAVEUP\t' "$out/nearclique.tsv" | cut -f2 | while IFS= read -r label; do
  # label: "nearclique n=N k=K F=SHAPE seed=S"
  k=$(sed -E 's/.* k=([0-9]+) .*/\1/' <<<"$label")
  shape=$(sed -E 's/.* F=([a-z]+) .*/\1/' <<<"$label")
  seed=$(sed -E 's/.* seed=([0-9]+)$/\1/' <<<"$label")
  line=$(python3 -I gen.py nearclique "$seed" "$k" "$shape")
  [ "$(cut -f2 <<<"$line")" = "$label" ] || { echo "label mismatch: $label" >&2; exit 1; }
  echo "$line"
done > "$out/nearclique-gaveup.g6"
nice -n 19 "$bin" hampath --print < "$out/nearclique-gaveup.g6" > "$out/nearclique-resolved.raw"
grep '^PATH' "$out/nearclique-resolved.raw" > "$out/nearclique-resolved.paths" || true
{
  printf 'label\tn\tm\tk\tstatus\tpaths\trestarts\tmoves\tms\tprobe_status\tprobe_nodes\tprobe_ms\n'
  grep '^HAMPATH' "$out/nearclique-resolved.raw" | cut -f2- | while IFS=$'\t' read -r label rest; do
    p=$(awk -F'\t' -v l="$label" '$2 == l {print $8 "\t" $10 "\t" $11}' "$out/nearclique.tsv")
    printf '%s\t%s\t%s\n' "$label" "$rest" "$p"
  done
} > "$out/nearclique-resolved.tsv"
rm "$out/nearclique-resolved.raw"
python3 -I check_paths.py "$out/nearclique-gaveup.g6" "$out/nearclique-resolved.paths" "$out/nearclique.tsv"
