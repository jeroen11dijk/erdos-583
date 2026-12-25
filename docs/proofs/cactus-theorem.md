# Cactus theorem

The paper proof that `lean/Gallai/Cactus.lean` and `lean/Gallai/CactusUpper.lean` follow.
Context: [the README](../../README.md).

- Computer checks: `583/rs/probe/cactus.py` (exact path numbers, all cacti with n ≤ 10) and
  `583/rs/probe/cactus_split.py` (the construction, on 6,100 random cacti up to 10,000 vertices).
- Known special cases: trees (classical, p = odd/2), unicyclic graphs (Arumugam–Suresh Suseela
  1998) and maximum degree 3 (Masařík–Włodarczyk–Yıldız 2026). Arumugam–Sahul Hamid–Abraham
  (J. Discrete Math. 2013, doi 10.1155/2013/721051), where p is the "acyclic path decomposition
  number" π_a, has only trees, unicyclic graphs and cycles sharing one vertex (Theorem 22,
  consistent with p = h here). Their open problem (i) asks which graphs have π = k/2 (cycles
  allowed); for p and cacti, the answer here is: exactly those with no hanging cycle. We have not
  found the general formula in the literature.

## Statement

Graphs are finite and simple. A **cactus** is a connected graph in which every edge
lies on at most one cycle. A **hanging cycle** is a cycle with exactly one vertex of
degree $\ge 3$. Write $p(G)$ for the fewest paths that partition $E(G)$, $\mathrm{odd}(G)$
for the number of odd-degree vertices, and $h(G)$ for the number of hanging cycles.

> **Theorem.** If $G$ is a cactus that is not a single cycle, then
> $$p(G) = \tfrac12\,\mathrm{odd}(G) + h(G).$$

(A lone cycle has $p = 2$, $\mathrm{odd} = h = 0$, which is why it is excluded.)

## Tool: transitions

A **transition system** $T$ picks, at every vertex $v$, a set of disjoint pairs of edges
at $v$. Edges at $v$ in no pair are **free at $v$**. Following pairs gives **routes**:
maximal trails whose consecutive edges are paired at the vertex between them.

- Every path decomposition gives a transition system: pair consecutive edges of each path.
  The free edge-ends are exactly the path ends.
- Conversely, if every route of $T$ is a path, the routes form a path decomposition with
  $\tfrac12 \sum_v \mathrm{free}_T(v)$ paths, since each path has two ends.

**Parity.** In any path decomposition the number of ends at $v$ is $\equiv \deg v \pmod 2$,
because the edges at $v$ that are not ends come in pairs. So an odd vertex has $\ge 1$ end.

Facts about cacti we use: (C1) the edges of any cycle form one of the cactus's cycles, so
every closed trail with no repeated inner vertex *is* a cactus cycle; (C2) a vertex on a
cycle $C$ meets exactly two edges of $C$, and different cycles at $v$ share no edge, so the
edges at $v$ split into **classes**: one 2-element class per cycle through $v$ and singletons
(bridges).

A vertex $v \in C$ is a **break of $C$** under $T$ if its two $C$-edges are not paired with
each other.

## Lower bound: $p \ge \tfrac12\mathrm{odd} + h$

Take any path decomposition.

1. Each odd vertex carries $\ge 1$ end (parity).
2. Let $C$ be a hanging cycle at $v$, with other vertices $u_1,\dots,u_{\ell-1}$ (all of
   degree 2). If no $u_i$ is an end, the path containing $vu_1$ continues along
   $u_1,\dots,u_{\ell-1}$ and comes back to $v$, so it visits $v$ twice. That's impossible.
   So some $u_i$ is an end, and since $\deg u_i = 2$ is even, it carries exactly **2** ends.
3. These are all different vertices: the $u_i$ are even, and two hanging cycles share at
   most one vertex, which would have degree $\ge 4$ and so is not a $u_i$.

So there are at least $\mathrm{odd} + 2h$ ends, which gives at least $\tfrac12\mathrm{odd}+h$ paths. $\square$

## Upper bound: a construction with exactly that many paths

**Lemma (free breaks).** If $\deg v = d \ge 3$, there is a pairing at $v$ that leaves
exactly $d \bmod 2$ edges free and never pairs two edges of the same class.

*Proof.* List the edges at $v$ so that each class is consecutive.
- $d$ even ($\ge 4$): pair $e_i$ with $e_{i+d/2}$ for $i \le d/2$. Members of one class sit
  at distance $\le 1 < d/2$, so no pair lies inside a class.
- $d$ odd: leave one edge free, taken from a 2-class if there is one. If $d-1 \ge 4$, pair
  the rest as above. If $d = 3$, the classes are $\{2,1\}$ or $\{1,1,1\}$, and in both
  cases the two remaining edges are in different classes. $\square$

So such a $v$ is a break of **every** cycle through it, at no extra ends beyond parity.

**Construction.** Define $T$:
- $\deg v \ge 3$: the pairing of the lemma.
- $\deg v = 2$: pair the two edges, except at one chosen vertex $u_C \ne v$ on each hanging
  cycle $C$ (attached at $v$), where both edges stay free.
- $\deg v = 1$: the edge is free.

**Every cycle has $\ge 2$ breaks.** A cycle with $\ge 2$ vertices of degree $\ge 3$ gets
them from the lemma. A hanging cycle gets its attachment vertex plus $u_C$. A cycle with
no vertex of degree $\ge 3$ is a whole component, so it is all of $G$, which is excluded.

**Every route is a path.** Suppose a route repeats a vertex (closed routes included). Take
two occurrences of the same vertex as close together as possible along the route. In
between lies a closed trail $w_0 w_1 \dots w_m = w_0$ with $w_1,\dots,w_{m-1}$ distinct,
and $m \ge 3$ because $G$ is simple. By (C1) it is a cactus cycle $C$. At every inner
$w_i$ the route goes from one $C$-edge to the other, so $w_i$ is not a break. Then $C$
has at most one break ($w_0$), which contradicts the previous step.

**Count.** Free edge-ends: 1 at each odd vertex (the lemma, or degree 1), 2 at each $u_C$,
and 0 elsewhere. That's $\mathrm{odd} + 2h$ ends, so $\tfrac12\mathrm{odd}+h$ paths. This
matches the lower bound. $\blacksquare$

## Corollary: cacti satisfy Gallai

The $\mathrm{odd}$ odd vertices and the $\ge 2h$ degree-2 vertices of hanging cycles are
pairwise distinct (lower bound, step 3), so $\mathrm{odd} + 2h \le n$, and
$p \le n/2 \le \lceil n/2 \rceil$. Equality needs every vertex to be odd or to lie on a
hanging cycle as one of its degree-2 vertices, with hanging cycles that are triangles.
So cacti can reach the bound but never pass it.

## Notes

- Natural next question: blocks that are small dense pieces rather than
  cycles (see `583/explore/BLOCKS.md`). The lower-bound argument is local to a block. The upper bound needs a
  replacement for "two breaks per cycle".
- **Formally verified in Lean 4 + Mathlib (2026-12-02)**: `lean/`,
  theorem `Gallai.pathNumber_cactus`, corollary `Gallai.pathNumber_cactus_le_half`. There is
  no `sorry`, and the only axioms are Lean's standard three. Overview in `ROADMAP.md` there.
  Differences from this note:
  - The lower bound needs no "not a single cycle" condition.
  - The upper bound goes through a general **transition theorem**: in *any* graph,
    pairings with at least two breaks on every cycle give a decomposition into
    (unpaired ends)/2 paths. It is proven by induction on edges: delete an edge at an
    unpaired end, recurse, reattach. "Every route is a path" is never needed directly.
  - Along the way: forests have $p = \mathrm{odd}/2$, and no path contains a whole cycle.
- **Converse, proven in Lean 2026-12-02** (`Gallai.pathNumber_isLeast`, `Converse.lean`):
  every path decomposition comes from such pairings (pair the two path edges at each inner
  vertex). A cycle with at most one break, read from that break, has every pair of
  consecutive edges on the same path, so one path would hold the whole cycle, which is
  impossible. So **$p(G)$ = min over pairings with two breaks per cycle of (unpaired
  ends)/2**, for every graph. Gallai's conjecture becomes a pure pairing problem: find
  pairings with two breaks on every cycle and at most $2\lceil n/2\rceil$ unpaired ends.
