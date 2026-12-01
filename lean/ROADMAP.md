# Gallai in Lean — roadmap

Lean 4 v4.36.0 + Mathlib v4.36.0 (pinned in `lean-toolchain` / `lakefile.toml`).
Setup on the home NixOS box: `elan` from nixpkgs (`nix profile add nixpkgs#elan`). Its
toolchains are patchelf'd, so no nix-ld is needed. Prebuilt Mathlib: `lake exe cache get`.
Check one file in ~7 s: `lake env lean Gallai/Cactus.lean`. Everything: `lake build`.
Check that nothing hides a sorry: `#print axioms <theorem>` should list only
`propext, Classical.choice, Quot.sound`.

Paper proof followed: vault `Areas/Algorithmics/Graph theory/Proofs/Cactus theorem.md`.

## Done: the cactus theorem, no sorry anywhere (2026-12-02)

`Gallai.pathNumber_cactus`: for a cactus `G` that is not a single cycle,
`pathNumber G = oddCount G / 2 + hangingCount G`.
`Gallai.pathNumber_cactus_le_half`: so `pathNumber G ≤ n / 2` (Gallai holds for cacti).

| file | what |
|---|---|
| `Decomposition.lean` | path decompositions, `pathNumber`, path-end counting; **p ≥ odd/2 for all graphs** |
| `Cycles.lean` | path edge counts at a vertex; **no path contains a whole cycle** |
| `Forest.lean` | **forests: p = odd/2** (leaf-to-leaf path, delete, recurse) |
| `Cactus.lean` | definitions (cycle sets, cactus, hanging); **lower bound odd/2 + h ≤ p** |
| `Transitions.lean` | **transition theorem** (any graph): pairings at vertices with ≥ 2 breaks per cycle give a decomposition into (unpaired ends)/2 paths |
| `FreeBreak.lean` | free-break lemma: pair across classes of size ≤ 2, leave ≤ #s mod 2 |
| `CactusUpper.lean` | cactus pairings, two breaks per cycle, ≤ odd + 2h unpaired ends; **upper bound, theorem, corollary** |
| `Examples.lean` | sanity: the triangle is a cycle set; the 5-vertex path has p = 1 |

Design notes:
- The upper bound went through a general **transition theorem**, by induction on edges
  (delete an edge at an unpaired end, recurse, reattach). This replaced the split-graph plan:
  no route-following and no auxiliary graph.
- In Lean the lower bound needs no "not a single cycle" condition.

## Next ideas
- **Converse of the transition theorem** (likely folklore): every path decomposition comes
  from pairings with ≥ 2 breaks per cycle (else one path would contain a whole cycle). Then
  `p(G) = min over such pairings of (unpaired ends)/2`, an exact restatement of Gallai's
  conjecture as a pairing problem. Most pieces exist (`not_contains_cycle`, closure along
  a cycle).
- Beyond cacti (handover question): the transition theorem applies to every graph, so
  "find pairings with two breaks per cycle and few unpaired ends" is the general tool.
- Lovász 1968 (decomposition into ⌊n/2⌋ paths and cycles), the root of the literature.
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; ours aren't (warnings only). Switch with
  `module` + `public import` once the API settles.
- `FreeBreak.lean` imports `Mathlib.Tactic` (slow first build); could be trimmed.
