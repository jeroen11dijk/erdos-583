# Gallai in Lean — roadmap

Lean 4 v4.36.0 + Mathlib v4.36.0 (pinned in `lean-toolchain` / `lakefile.toml`).
Setup on the home NixOS box: `elan` from nixpkgs (`nix profile add nixpkgs#elan`). Its
toolchains are patchelf'd, so no nix-ld is needed. Prebuilt Mathlib: `lake exe cache get`.
Check one file in ~7 s: `lake env lean Gallai/Cactus.lean`. Everything: `lake build`.

Paper proof followed: vault `Areas/Algorithmics/Graph theory/Proofs/Cactus theorem.md`.

## Milestones

- [x] **M1 Decompositions** (`Gallai/Decomposition.lean`, no sorry, 2026-12-02):
  `PathDecomposition`, `pathNumber`, degree = Σ per-path counts, an odd vertex is a path end,
  **p ≥ odd/2 for every finite simple graph** (`card_odd_div_two_le_pathNumber`).
- [ ] **M2 Lower bound with hanging cycles** (`le_pathNumber`). Steps:
  - ends at a degree-2 vertex: 0 or 2 (parity + countP ≤ degree);
  - a path that enters a hanging cycle and has no end on its degree-2 vertices runs round
    the cycle and revisits the attachment vertex, which contradicts `IsPath`;
  - degree-2 vertices of different hanging cycles are distinct;
  - count: Σ ends ≥ odd + 2h and Σ ends ≤ 2·#paths.
- [ ] **M3 Free-break lemma**: pure finite combinatorics. Classes of size ≤ 2, d ≥ 3 elements
  → a pairing that leaves d mod 2 free and never pairs within a class.
- [ ] **M4 Upper bound** (`pathNumber_le_cactus`). Design choice still open:
  - (a) as on paper: transition systems → routes → "every route is a path". Most faithful,
    but the route-following machinery is the biggest piece of new Lean.
  - (b) induction on the cactus: peel off a leaf block (pendant edge or end cycle) and
    extend a decomposition of the rest. Probably less machinery; needs "a cactus has a
    leaf block". Worth a paper sketch before choosing.
- [ ] **M5 Corollary** `pathNumber_cactus_le_half` (p ≤ n/2) from M2's disjointness + M4.

## Later: other results worth formalizing
- Trees (h = 0 special case) once M4 exists.
- Lovász 1968 (decomposition into ⌊n/2⌋ paths *and cycles*), the root of the literature.
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; our files aren't (warnings only). Switching
  means `module` + `public import`/`public section`, worth doing once the API settles.
