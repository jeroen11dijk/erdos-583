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
| `PathsCycles.lean` | paths-and-cycles decompositions, `pcNumber ≤ pathNumber`, `odd/2 ≤ pcNumber`, sharpness of Lovász with ≤ 1 even vertex (Lovász's upper bound itself: not yet) |
| `Converse.lean` | **converse** (any graph): every decomposition comes from pairings with ≥ 2 breaks per cycle and ≤ 2 unpaired ends per path. `pathNumber_isLeast`: p(G) = least (unpaired ends)/2 over such pairings |

## Done: p(G) as a pairing problem (2026-12-02)

`Gallai.pathNumber_isLeast G : IsLeast {k | ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount / 2 = k} (pathNumber G)`.
Gallai's conjecture is therefore equivalent to: every connected graph on n vertices has
pairings at its vertices with two breaks on every cycle and at most 2⌈n/2⌉ unpaired ends.
Proof of the converse half: pair the two path edges at each inner vertex (`ofDecomposition`).
A cycle with ≤ 1 break, started at that break, has every consecutive edge pair on one path
(`edges_of_link`), so one path holds the whole cycle (`not_contains_cycle`).

Design notes:
- The upper bound went through a general **transition theorem**, by induction on edges
  (delete an edge at an unpaired end, recurse, reattach). This replaced the split-graph plan:
  no route-following and no auxiliary graph.
- In Lean the lower bound needs no "not a single cycle" condition.

## In progress: Lovász 1968 (≤ ⌊n/2⌋ paths and cycles)

`PathsCycles.lean` (2026-12-02, no sorry): `PCDecomposition`, `pcNumber`,
`pcNumber_le_pathNumber`, `card_odd_div_two_le_pcNumber` (cycles have no ends), and
`half_le_pcNumber`: with at most one even vertex, `⌊n/2⌋ ≤ pcNumber`, so the bound is sharp.

Also done: `sigma` (non-isolated vertices), `pathNumber_le_card_edges`, and the **base case**
`pcNumber_le_of_lambda_nonpos` (`2|E| ≤ σ` → `pcNumber ≤ σ/2`).

**Source found** (2026-12-02): Lovász, "On covering of graphs", Tihany 1966 / Academic Press
1968, Theorem 1, pp. 231–234. The scan is at `~/Documents/erdos/lovasz-1968-covering.pdf`,
gitignored because it is copyrighted. Paper proof with two clarifications: vault
`Proofs/Lovász paths and cycles.md`.

Plan for the rest (prove `pcNumber G ≤ sigma G / 2` by strong induction on `2|E| − σ`):
1. **Rerouting lemma (the core).** `G₁`, a vertex `x`, `R` = the even neighbours of `x`,
   `G' = G₁ − {ax : a ∈ R}`. If every neighbour of `x` is odd in `G'`, any decomposition of `G'`
   gives one of `G₁` of the same size. Proof by Lovász's chains `a_{i,μ}` (a choice `U(a)` of a
   path starting at each neighbour, injectivity, then the four cases (1)–(4)). Possible
   simplification to try first: insert the removed edges one at a time, each step following
   one chain. That would avoid indexing all chains at once.
2. **Case B** (a non-isolated even vertex `y`, `x ~ y`): `λ(G') < λ(G)`, `σ(G') ≤ σ(G)`, apply 1.
3. **Case A** (all non-isolated vertices odd, some `deg x ≥ 3`): subdivide `xz` by a new vertex
   (graph on `Option V`, so the induction must quantify over vertex types). Apply 1 with
   `R = {y}`. Contract back: by counting ends, `y` is not a path end. This is fiddly walk surgery.
4. Assemble: `pcNumber G ≤ sigma G / 2 ≤ n / 2`. Corollaries: Gallai holds with ≤ 1 even
   vertex (with `half_le_pcNumber`: `pcNumber = ⌊n/2⌋` there), and Theorem 2
   (`u/2 + g − 1` paths).

## Next ideas
- ~~Converse of the transition theorem~~: done, `Converse.lean`.
- State Gallai's conjecture itself in Lean (connected `G` → `pathNumber G ≤ (n+1)/2`), and
  prove its equivalence with the pairing form as a one-liner from `pathNumber_isLeast`.
- Beyond cacti (handover question): the transition theorem applies to every graph, so
  "find pairings with two breaks per cycle and few unpaired ends" is the general tool.
- Lovász 1968 (decomposition into ⌊n/2⌋ paths and cycles), the root of the literature.
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; ours aren't (warnings only). Switch with
  `module` + `public import` once the API settles.
- `FreeBreak.lean` imports `Mathlib.Tactic` (slow first build); could be trimmed.
