# Gallai in Lean — roadmap

Lean 4 v4.36.0 + Mathlib v4.36.0 (pinned in `lean-toolchain` / `lakefile.toml`).
Setup on the home NixOS box: `elan` from nixpkgs (`nix profile add nixpkgs#elan`). Its
toolchains are patchelf'd, so no nix-ld is needed. Prebuilt Mathlib: `lake exe cache get`.
Check one file in ~7 s: `lake env lean Gallai/Cactus.lean`. Everything: `lake build`.
Check that nothing hides a sorry: `#print axioms <theorem>` should list only
`propext, Classical.choice, Quot.sound`.

Paper proof followed: vault `Areas/Algorithmics/Graph theory/Proofs/Cactus theorem.md`.

## Done (no sorry)

- **Decomposition.lean**: `PathDecomposition`, `pathNumber`; degree = Σ per-path counts;
  path-end counting (`endList`, `ends`, `ends x ≡ deg x mod 2`);
  **p ≥ odd/2 for every finite simple graph** (`card_odd_div_two_le_pathNumber`).
- **Cycles.lean**: a path has ≤ 2 edges at a vertex and ≤ 1 at an end; every cycle vertex
  lies on two cycle edges; **no path contains all edges of a cycle**
  (`IsPath.not_contains_cycle`).
- **Forest.lean**: **every forest splits into exactly odd/2 paths**
  (`forest_decomposition`), so **p(F) = odd(F)/2** (`pathNumber_forest`). Induction:
  path between two leaves, delete its edges, recurse.
- **Cactus.lean, lower bound**: **odd/2 + h ≤ p for every cactus** (`le_pathNumber`).
  The cactus hypothesis is only used to give different hanging cycles different vertices.

## Open (2 sorry)

- [ ] **M3 Free-break lemma**: pure finite combinatorics. Classes of size ≤ 2, d ≥ 3 elements
  → a pairing that leaves d mod 2 free and never pairs within a class.
- [ ] **M4 Upper bound** (`pathNumber_le_cactus`). Plan: **split vertices, then use the forest
  theorem.**
  1. Choose pairings at each vertex as in the paper (free-break lemma, plus one extra break
     per hanging cycle).
  2. Build the split graph `G*`: one copy of `v` per pair, and one per free edge-end
     (vertex type `V × Sym2 (Sym2 V)`, copy = the pair as an unordered pair of edges).
     `G*` has max degree 2 and the same edges as `G`, and its odd vertices are the free ends:
     odd(G) + 2h of them.
  3. `G*` is acyclic, and each `G*`-path maps to a `G`-path. Both come from one lemma:
     a compatible walk that repeats a vertex contains a cycle of `G` with at most one break.
  4. The forest theorem on `G*` gives (odd + 2h)/2 paths; map them to `G`.
  Rejected: induction on leaf blocks. The splice at a hanging cycle needs control over
  *where* paths end, which forces a statement as strong as the pairing construction anyway.
- [ ] **M5 Corollary** `pathNumber_cactus_le_half` (p ≤ n/2): M4 plus "hanging cycles have
  ≥ 2 private degree-2 vertices".

## Later: other results worth formalizing
- Lovász 1968 (decomposition into ⌊n/2⌋ paths *and cycles*), the root of the literature.
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; ours aren't (warnings only). Switch with
  `module` + `public import` once the API settles.
