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
| `PathsCycles.lean` | paths-and-cycles decompositions, `pcNumber ≤ pathNumber`, `odd/2 ≤ pcNumber`, sharpness of Lovász with ≤ 1 even vertex, `sigma`, base case |
| `ListPieces.lean` | pieces as vertex lists (`LDecomp`), conversion to `PCDecomposition` via `Walk.ofSupport`; odd vertices are path ends |
| `Reroute.lean` | Lovász rerouting, one piece (`newOpen`: reverse the part before/after `x`, or extend/close at `x`) |
| `RerouteGlobal.lean` | **rerouting lemma** `LDecomp.reroute` (H' = closure under "vertex before x", counting for disjointness) |
| `LovaszPivot.lean` | delete the edges from `x` to its even neighbours: degrees, `|E|`, `σ` |
| `LovaszPendant.lean` | case A helpers: drop a pendant edge; move a decomposition from `Option V` back to `V` |
| `Lovasz.lean` | **Lovász 1968**: `lovasz` (≤ ⌊n/2⌋), `lovasz_sigma` (≤ σ/2), `pcNumber_eq_of_one_even` |
| `LovaszPaths.lean` | **Lovász Theorem 2**: `lovasz_paths` (≤ u/2 + g − 1 paths when g ≥ 1), `pathNumber_le_card_sub_one` (≤ n − 1 paths, any graph) |
| `PyberPrep.lean` | cycle-piece count `ncyc`, rotating a cycle to start at any vertex, list helpers |
| `Pyber.lean` | **Pyber's Lemma 1.1** `LDecomp.pyber_chain`: in a cycle-minimal decomposition every cycle vertex has two even neighbours on the cycle |
| `PyberMain.lean` | **Pyber 1996**: `pyber` (even vertices induce a forest → ≤ ⌊n/2⌋ paths), `pyber_of_cycles` (every cycle has an odd vertex) |
| `Converse.lean` | **converse** (any graph): every decomposition comes from pairings with ≥ 2 breaks per cycle and ≤ 2 unpaired ends per path. `pathNumber_isLeast`: p(G) = least (unpaired ends)/2 over such pairings |
| `Official.lean` | **bridge to the official statement** `Erdos583.erdos_583`: `hasPathDecomp_iff` (official form with bound k ⟺ `pathNumber G ≤ k`), `statement_iff` (official statement ⟺ `GallaiConjecture`), official-form corollaries for ≤ 1 even vertex, Pyber, cacti |

## Done: gluing at a cut vertex (2026-12-08)

`Glue.lean`. Setting: `G = B ⊔ R` with `Sep B R v` (no vertex other than `v` has edges in both).
- `Sep.isCycle_oneSide`: every cycle of `B ⊔ R` lies in `B` or in `R` (rotate the cycle to `v`
  if it passes `v`; along a path whose inner vertices avoid `v`, consecutive edges stay on one
  side).
- `Sep.exists_split`: a pairing of `B ⊔ R` with two breaks restricts (`Transitions.toSub`) to such
  pairings of `B` and `R` with `free(B) + free(R) ≤ free(T) + 2 min(t_B, t_R)`. At `v` the
  `B`-edges paired across and the `R`-edges paired across are equally many (`card_cross_le`).
- `Glue.exists_glue`: pairings of `B` and `R` with two breaks combine (`Glue.glue`: keep both, and
  pair the i-th unpaired `B`-edge at `v` with the i-th unpaired `R`-edge, i < min) into one of
  `B ⊔ R` with exactly `free(B) + free(R) − 2 min(t_B, t_R)` unpaired ends.
- `Glue.pathNumber_glue`: `p(B ⊔ R)` is the least `(free(B) + free(R) − 2 min(t_B, t_R)) / 2`
  over such pairs of pairings. This is the gluing lemma of `583/explore/BLOCKS.md` in pairing
  form; it was checked there on all 8,066 cut-vertex splits of outerplanar graphs with n ≤ 9.

## Done: block lower bound at a cut vertex, and single cycles (2026-12-08)

`BlockBound.lean`.
- `Transitions.card_freeAt_add_even`: the unpaired ends at `x` have the parity of `deg x` (the
  paired edges come in pairs, `even_card_of_pairing`).
- `Transitions.excess T U`: unpaired ends away from the roots `U`, beyond the one each odd vertex
  must have; `rootedCost H U` is its least value over pairings with two breaks, halved.
- `pathNumber_eq_rootedCost`: `p(G) = odd(G)/2 + rootedCost G ∅`.
- `Sep.rootedCost_le_sup`: `c_{U+v}(B) + c_{U+v}(R) ≤ c_U(B ⊔ R)`. Away from `v` each vertex
  lies on one side, so its unpaired ends split exactly; at `v` the term is dropped.
- `Sep.pathNumber_ge`: `p(B ⊔ R) ≥ odd/2 + c_v(B) + c_v(R)`. Iterating over the block-cut tree
  gives the lower bound `odd/2 + Σ_B c(B)` of `583/explore/BLOCKS.md`.

`Leaves.lean`: `pathNumber_leaves`. A star `S` at `v` with `L ≥ deg_B v` edges, meeting `B`
only at `v`, gives `p(B ⊔ S) = ⌈(oi + L)/2⌉ + c_v(B)` (`oi`: odd vertices of `B` other than `v`).
Upper bound: glue an optimal rooted pairing of `B` with `Transitions.pairUp`, which pairs the
first `2k` edges at `v` and leaves `L − 2k` free (`card_freeAt_pairUp`); pick `L − 2k` within 1
of `t_B`. Lower bound: `pathNumber_glue` and parity (`freeCount_even`, `freeCount_eq_root`). A
star has no cycles (`IsStar.twoBreaks`, via `IsCycle.getVert_injOn`). This makes the rooted
bound of `583/explore/rooted_gallai.py` the `⌊n/2⌋` form for `B` plus leaves.

`CutExact.lean`: `Sep.pathNumber_eq_iff`. The block lower bound at one cut vertex is attained
iff `D_v(B) ≤ deg_R v + ε` and `D_v(R) ≤ deg_B v + ε` (`ε = [deg v odd]`), where `demand H v` is
the least number of free ends at `v` over pairings reaching `c_v(H)`. Tool:
`Transitions.unpair` / `exists_raise` (unpairing at `v` raises the ends there by 2, keeps two
breaks, changes nothing elsewhere). Also `Sep.oddCount_sup`, `Sep.degree_at`.

`Official.lean`: `pathNumber_le_two_of_cycle` (one edge plus the rest) and
`erdos_583_of_cactus'`, the official form for every cactus, a single cycle included.

## Done: bridge to the official statement (2026-12-08)

`Official.lean` copies `IsPathSubgraph` and `IsDecomposition` verbatim from
google-deepmind/formal-conjectures (Apache-2.0), so nothing depends on that repository.
- `hasPathDecomp_iff`: a `Finset G.Subgraph` of path subgraphs decomposing `G` with at most k
  members exists iff `pathNumber G ≤ k`. Our → official: map each path to `toSubgraph` and take
  the `toFinset`; duplicates can only shrink it, and different paths share no edge
  (`PathDecomposition.eq_of_mem_edges`). Official → ours: choose a path for each member.
- `ceil_half`: `⌈(n : ℚ)/2⌉₊ = (n+1)/2`.
- `statement_iff : Statement.{u} ↔ GallaiConjecture.{u}`, where `Statement` is the official
  theorem's proposition and `GallaiConjecture` says connected `G` → `pathNumber G ≤ (n+1)/2`.
- `erdos_583_of_one_even`, `erdos_583_of_pyber`, `erdos_583_of_cactus`: the official conclusion
  for these classes. The cactus one excludes a single cycle; C_n needs 2 paths, which is in
  bounds for n ≥ 3, but `pathNumber` of a cycle is not proved yet.
- `gallaiConjecture_iff_pairings`: the conjecture ⟺ every connected graph has pairings with two
  breaks per cycle and `freeCount / 2 ≤ (n+1)/2` (from `pathNumber_isLeast`).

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

## Done: Lovász 1968, no sorry (2026-12-02)

`Gallai.lovasz G : pcNumber G ≤ Fintype.card V / 2`: every graph splits into at most ⌊n/2⌋
paths and cycles. Stronger: `lovasz_sigma` (≤ σ/2, σ = non-isolated vertices).
`pcNumber_eq_of_one_even`: with at most one even vertex, exactly ⌊n/2⌋.
`pathNumber_le_of_one_even`: **Gallai holds for every graph with at most one even vertex**
(connected or not): no room for cycles, so the pieces are all paths.

Source: Lovász, "On covering of graphs", Tihany 1966 / Academic Press 1968, Theorem 1,
pp. 231–234. The scan is at `~/Documents/erdos/lovasz-1968-covering.pdf`, gitignored because
it is copyrighted. Paper proof: vault `Proofs/Lovász paths and cycles.md`.

Differences from the paper (all simplifications for Lean):
- **Pieces as vertex lists** (`LDecomp`), converted to walks only once at the end. Cutting and
  re-gluing paths is list surgery.
- **Rerouting without chains.** Lovász indexes chains `a_{i,μ}` and proves them distinct. Here
  `H'` is the closure of the removed neighbours under `pred` ("vertex just before x"). Only
  injectivity of `pred` is needed, never termination. Disjointness of the new pieces follows
  from counting: a covering edge list of length |E| has no repeats.
- **Case A by a pendant, not a subdivision.** Lovász subdivides `xz` by `y` and later contracts.
  We hang `none — some z` on `Option V`; pivoting at `x` then deletes exactly `xz`, so the
  induction runs on the same graph `G − xz + zy`. Afterwards we only drop the pendant edge from
  the path that ends there.
- Induction on `λ = 2|E| − σ` over all vertex types in one universe (case A changes the type).

**Theorem 2, also done (2026-12-02, `LovaszPaths.lean`):** `lovasz_paths`: with `u` odd and
`g ≥ 1` even vertices, at most `u/2 + g − 1` paths. `pathNumber_le_card_sub_one`: every graph
is at most `n − 1` paths. Lovász hangs pendants on all but one even vertex at once. Here we hang
them one at a time (induction on `g`). Base `g = 1`: Theorem 1's `⌊n/2⌋ = u/2` pieces leave no
room for a cycle. Step: recurse on `pend G z` for an even `z`, then drop the pendant
(`dropPendant` and `ofMapSome` now also report that each piece keeps its open/closed flag).

## Done: Pyber 1996, no sorry (2026-12-02)

`Gallai.pyber G (hF : (G.induce {v | Even (G.degree v)}).IsAcyclic) : pathNumber G ≤ n / 2`.
`Gallai.pyber_of_cycles`: the same, with the paper's hypothesis "every cycle of G contains a
vertex of odd degree". Neither needs connectivity.

Source: L. Pyber, "Covering the edges of a connected graph by paths", JCTB 66 (1996) 152–159,
Theorem 0 with Lemma 1.1 and Corollary 1.2. The scan is at `~/Documents/erdos/pyber-1996.pdf`,
gitignored. Fan 2005 (`fan-2005.pdf`) generalises it, but its proof needs more machinery.

Proof as in the paper:
- Among Lovász decompositions with ≤ ⌊n/2⌋ pieces, take one with the fewest cycles.
- If a cycle C remains, then every x ∈ C has two even neighbours on C (`pyber_chain`). The
  argument follows a chain of path ends from each cycle-neighbour of x. If the chain stops at an
  odd vertex whose path avoids x, or at an even vertex off C, an exchange removes a cycle.
- So the even vertices of C induce a graph of minimum degree ≥ 2. That graph is not acyclic
  (Mathlib: `IsAcyclic.ncard_edgeSet_add_one_le_card`), a contradiction.

Lean differences: as in Lovász, the chain is a closure under an injective `pred`, and
disjointness comes from counting. The cycle is first rotated to start at x (`LDecomp.rotate`),
so both of its edges at x are explicit list ends. The two exchanges are one construction: the
opened cycle `Cs` absorbs the edge `ex` when the chain stops at an even vertex e.

Not done: Fan 2005 (blocks of the E-subgraph triangle-free with max degree ≤ 3).

## Literature context (laptop-session check, 2026-12-02; not yet verified first-hand)
- Computation to n = 11 is published: "On Computing the Path Number of a Graph" (ENTCS 2019,
  ILP) covers all graphs with ≤ 11 vertices, bipartite graphs ≤ 16, regular graphs ≤ 14. The
  ⌈n/2⌉ form to n = 11 is also on the Erdős #583 forum (Aug 2026) and in
  github.com/Darrenus/erdos583-gallai (n = 12 running). Possibly new on our side: the ⌊n/2⌋ /
  semi-clique form and the Eulerian n = 12/13 runs.
- Zhang–Liu–Hong, arXiv:2611.21673: ⌊n/2⌋ for connected K5-minor-free graphs except K3 and
  K5 − e. With Bonamy–Perrett (max degree ≤ 5), any counterexample has a K5 minor and a vertex of
  degree ≥ 6.
- No Lean formalisation of Lovász 1968 was found.

## Next ideas
- ~~Converse of the transition theorem~~: done, `Converse.lean`.
- ~~State Gallai's conjecture in Lean, equivalent to the pairing form~~: done,
  `Official.GallaiConjecture`, `gallaiConjecture_iff_pairings`.
- ~~Bridge to the official statement~~: done, `Official.lean`.
- ~~p(C_n) ≤ 2, so the cactus corollary can drop the "not a single cycle" condition~~: done,
  `erdos_583_of_cactus'`.
- Beyond cacti (handover question): the transition theorem applies to every graph, so
  "find pairings with two breaks per cycle and few unpaired ends" is the general tool.
- ~~Lovász 1968~~: done, `Lovasz.lean`, including Gallai with ≤ 1 even vertex. Theorem 2
  done too (`LovaszPaths.lean`). ~~Pyber 1996~~: done (`PyberMain.lean`).
- Possibly Fan 2005 (generalises Pyber).
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; ours aren't (warnings only). Switch with
  `module` + `public import` once the API settles.
- `FreeBreak.lean` imports `Mathlib.Tactic` (slow first build); could be trimmed.
