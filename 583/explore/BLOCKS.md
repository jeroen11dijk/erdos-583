# Direction 1: blocks and the extra paths they cost (2026-12-08)

Jeroen picked direction 1 from `HANDOVER.md`: find exactly when a leaf block costs an extra path.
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
    `F?ouW` exception of the handover: the old rule "all inner vertices even" missed it.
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

## Next

1. Profiles of the families from the handover (diamonds, fans, more generally 2-connected
   outerplanar blocks) in closed form, with roots anywhere.
2. When are all penalties 0? A sufficient condition would turn the lower bound into an exact
   formula p = odd/2 + Σ c(B) for a class strictly larger than cacti.
3. Lean: the gluing lemma, then the block formula. The cactus proof is a special case, so it
   could be rederived on top.
4. Literature: the gluing lemma is natural and may be known (path number over cut vertices,
   possibly in the Arumugam et al. 2013 paper or in work on path numbers of block graphs).
