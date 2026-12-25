# Direction 1: blocks and the extra paths they cost (2026-12-08)

Direction 1 from [`OUTERPLANAR.md`](OUTERPLANAR.md): find exactly when a leaf block costs an extra path.
The answer below goes further: an exact formula for p(G) in terms of the blocks of G, checked
against every connected outerplanar graph with n ≤ 9.

## The gluing lemma (checked, not yet proved in Lean)

Let G = B ∪ R with B ∩ R = {v} (v a cut vertex, B and R edge-disjoint). Write m_B(t) for the
fewest paths in a path decomposition of B with exactly t path ends at v. Then

    p(G) = min over t, s of  m_B(t) + m_R(s) − min(t, s).

Why: a path of G meets v at most once, and v separates, so each path of G is a path of B, a path
of R, or a B-path and an R-path that both end at v, joined there. Conversely any B-path and
R-path ending at v join into a path, and each end at v can be used once.

Check: `python3 blocks.py check outerplanar-*.tsv` gives 0 mismatches over all 8,066 cut-vertex
splits of the 4,796 connected outerplanar graphs with n ≤ 9.

## Excess profiles

Count paths relative to the parity lower bound. For a block B with root set R (its cut vertices),
and t = (t_r) the numbers of path ends at the roots:

    x_B(t) = m_B(t) − (odd inner vertices of B + Σ t_r) / 2      (always ≥ 0, an integer)

An inner (non-cut) vertex has the same degree in B as in G, so **x_B depends only on B and which
of its vertices are cut vertices, not on the rest of G.** Iterating the gluing lemma over the
block-cut tree gives the **block formula**:

    p(G) − odd(G)/2 = min over all t of  Σ_B x_B(t_B)  +  Σ_v pen_v,
    pen_v = max(0, (t_max(v) − t_rest(v) − [deg v odd]) / 2),

where at a cut vertex v, t_max is the largest number of ends one block puts at v and t_rest the
sum over the other blocks at v. pen_v counts the ends at v that cannot be paired across blocks.

Check: `block_formula.py` computes this minimum by brute force over the block profiles, and it
equals the exact p(G) for **all 4,796** outerplanar graphs with n ≤ 9.

## Consequences

- **Lower bound for every graph:** p(G) ≥ odd(G)/2 + Σ_B c(B), with c(B) = min_t x_B(t), the
  *cost* of the block (penalties are ≥ 0). It is tight for 4,423 of the 4,796 outerplanar
  graphs; 372 miss by 1 and 1 (`H??F?zZ`) by 2.
- **When a leaf block costs an extra path:** exactly when c(B, v) ≥ 1, an intrinsic property of
  the rooted block. Examples:
  - a cycle rooted anywhere: x(0) = 2, x(2) = 1, cost 1 (the hanging cycle of the cactus theorem);
  - the diamond K4 − e rooted at a degree-3 vertex: cost 1 for every t, by density (5 edges, but
    paths in 4 vertices have ≤ 3 edges, so ≥ 2 paths while parity allows 1). This is the
    `F?ouW` exception of `OUTERPLANAR.md`: the old rule "all inner vertices even" missed it.
  - Among the 143 rooted 2-connected outerplanar graphs with n ≤ 7, 81 cost 0, 58 cost 1 and 4
    cost 2 (`rooted-blocks-3to7.tsv`, all 2,483 rooted 2-connected graphs with n ≤ 7).
- **The remaining gap is balance at cut vertices.** Example `E?zW`: a diamond whose two
  degree-3 vertices are both cut vertices, each also carrying one pendant edge. The diamond
  costs 0 only with 3 ends at each root (the three root-to-root paths a–b, a–c–b, a–d–b), and one
  pendant edge absorbs only one of them, so pen = 1 at each root and one extra path is
  unavoidable (min over t is 1).
- The cactus theorem is the special case where every block is an edge or a cycle: an edge costs
  0, a cycle with ≥ 2 cut vertices costs 0 (two root-to-root paths), a hanging cycle costs 1, and
  the penalties can always be made 0.

## Update (same day): proved in Lean, and what the penalties need

- **The gluing lemma is proved** in pairing form: `Gallai.Glue.pathNumber_glue` in
  `lean/Gallai/Glue.lean`, no sorry. Every cycle of `B ⊔ R` lies in one side; pairings split and
  glue, and p(B ⊔ R) = least (free(B) + free(R) − 2 min(t_B, t_R)) / 2.
- **Local demand/capacity test** (`local_condition.py`). For a block B at cut vertex v, let D and
  C be the least and greatest number of ends at v over B's minimum-cost end vectors. Condition:
  at every v, each block's D ≤ the other blocks' C summed, + [deg v odd].
  - Necessary: it never fails on a tight graph (4,423 tight, all satisfy it).
  - Not sufficient: 29 of the 373 non-tight graphs satisfy it. Example `G?B@l[`: a block of two
    triangles 5-6-7 with ears 5-0-7 and 6-2-7, pendant edges at 5 and 6. Its minimum-cost vectors
    at (5, 6) are (1,3), (3,1), (3,3): either root alone can take 1 end, but not both at once.
  So an exact zero-penalty criterion has to look at a block's end vectors jointly, not root by
  root. For blocks whose minimum-cost set is a product over the roots, the local condition is
  exact.
- **Cut-vertex reduction: known.** With the gluing lemma, hanging one or two pendant edges at v
  on each side shows that a smallest counterexample to the ⌊n/2⌋ form has no cut vertex
  splitting it into two sides with ≥ 3 vertices (≥ 4 for the side whose parity needs it).
  This is the leaf trick used by Zhang–Liu–Hong (arXiv:2611.21673) and, in a similar form, by
  Anto–Basavaraju (2-degenerate graphs). Worth formalizing as a corollary of
  `pathNumber_glue`, but it is not new.

## Update: the rooted Gallai bound (same day)

Lean: `lean/Gallai/BlockBound.lean` proves the lower bound at one cut vertex,
`p(B ∪ R) ≥ odd/2 + c_v(B) + c_v(R)` (`Sep.pathNumber_ge`), with `c_U` the rooted cost; it
iterates over the block-cut tree. Also `p(G) = odd/2 + c_∅(G)` (`pathNumber_eq_rootedCost`).

Computation (`rooted_gallai.py`): for every connected graph with n ≤ 7 and every root v,

    c_v(G) ≤ ⌊e_in / 2⌋,     e_in = even-degree vertices other than v.

No violations (4,306 rooted graphs at n = 7). But it is not new: `leaf_identity.py` checks (all
1,554 cases with n ≤ 6), and the gluing lemma with a star shows, that for L ≥ deg v leaves at v

    p(G + L leaves at v) = ⌈(oi + L) / 2⌉ + c_v(G),

(proved in Lean: `Gallai.pathNumber_leaves`, `lean/Gallai/Leaves.lean`),
so with oi + L odd the rooted bound is exactly the Bonamy–Perrett ⌊n/2⌋ form for G + L leaves
(never an odd semi-clique). The exhaustive runs to n = 11 therefore cover it for n + L ≤ 11, and
the rooted bound at a leaf root alone already implies Gallai. A refinement that would have given
Gallai directly, "the bound is met with t ≤ 2 ends at an even root, t = 1 at an odd root", is
false: K7 minus a K_{1,3}, rooted at its degree-3 vertex, needs t = 3 (the other exceptions at
n ≤ 7 are odd semi-cliques).

## Update: exactly when a cut vertex costs nothing extra (proved)

Rooted profiles are non-increasing: x(t + 2) ≤ x(t) (in pairing form: unpair one pair at v; no
other vertex changes and breaks only increase). So x(t) = c_v for every t from the **demand**
D_v (least t reaching the cost) up to deg v. At one cut vertex, with ε = [deg_G v odd]:

    p(B ∪ R) = odd/2 + c_v(B) + c_v(R)   ⟺   D_v(B) ≤ deg_R v + ε  and  D_v(R) ≤ deg_B v + ε.

`cut_exact.py`: agrees on all 9,928 cut-vertex splits of the outerplanar graphs with n ≤ 9, and
no profile increases. Lean: `Gallai.Sep.pathNumber_eq_iff` (`lean/Gallai/CutExact.lean`).
Examples: a hanging cycle has c = 1 and D = 2 at its root, and D = 2 always fits (the rest has
degree ≥ 2 at v, or degree 1 and then v is odd), so only the other side's demand can add a
path; the diamond rooted at a degree-3 vertex has c = 1, D = 1.
For several cut vertices the demands of one block are coupled across its roots (`G?B@l[`), so
the multi-vertex version needs joint demand sets, not one number per root.

Leaves, sharpened (Lean `pathNumber_leaves_iff`): a star of L leaves has cost 0 and demand
L mod 2, so p(B + L leaves at v) = odd/2 + c_v(B) iff D_v(B) ≤ L + ε. One leaf suffices when
D_v(B) ≤ 1.

## Dead end: count profiles at 2-vertex cuts

At a 2-cut {u, w} a G-path can cross between the sides twice (side B to R at u, back to B at w),
so joining depends on which of u, w each piece contains, and a three-piece join needs the two
outer pieces (same side) to be vertex-disjoint. A profile made of end counts at u and w cannot
see either. A quick test of the optimistic count formula on 2-connected graphs (n ≤ 7) matched
p(G) at only 153 of 730 cuts. Any 2-cut gluing lemma needs path types and disjointness, which is
the treewidth-style dynamic program, not a short formula.

## Next

1. Profiles of the families from `OUTERPLANAR.md` (diamonds, fans, more generally 2-connected
   outerplanar blocks) in closed form, with roots anywhere.
2. When are all penalties 0? A sufficient condition would turn the lower bound into an exact
   formula p = odd/2 + Σ c(B) for a class strictly larger than cacti.
3. Lean: the gluing lemma, then the block formula. The cactus proof is a special case, so it
   could be rederived on top.
4. Literature: the gluing lemma is natural and may be known (path number over cut vertices,
   possibly in the Arumugam et al. 2013 paper or in work on path numbers of block graphs).
