# Pyber: Gallai holds when the even vertices form a forest

Source: L. Pyber, "Covering the edges of a connected graph by paths", J. Combin. Theory Ser. B 66
(1996) 152–159: Theorem 0, Lemma 1.1, Corollary 1.2 (pp. 152–155). This is our write-up of that
proof, made while preparing the Lean version (`lean/Gallai/Pyber.lean`, `PyberMain.lean`).

Context: [the README](../../README.md), [Lovász paths and cycles](lovasz-1968.md).

## Statement

> **Theorem 0 (Pyber 1996).** If every cycle of $G$ contains a vertex of odd degree, then $G$
> decomposes into at most $\lfloor n/2\rfloor$ paths.

- Equivalently: the **E-subgraph**, the subgraph induced by the even-degree vertices, is a forest.
- No connectivity is needed.
- It extends Lovász's "at most one even vertex", since a single vertex is a forest.
- It is sharp. $K_{2m+1}$ minus $m-1$ disjoint edges needs $\lfloor n/2\rfloor + 1$ paths, and its
  only all-even cycle is one triangle.

## Proof

Take a decomposition into paths and cycles with at most $\lfloor n/2\rfloor$ pieces (Lovász).
Among those, choose one with the **fewest cycles**. We show it has no cycle at all.

**Lemma 1.1.** Let $C$ be a cycle of this decomposition and $x$ any vertex of $C$. Then $x$ has two
different neighbours *on $C$* that have *even* degree in $G$.

*Proof.* Let $a_1, a_2$ be the neighbours of $x$ on $C$. From each $a_i$ follow a chain:
- **If the current vertex $a$ is even, stop.**
- If it is odd, it is the end of some path $P(a)$ (odd vertices are path ends).
  - If $P(a)$ avoids $x$, stop.
  - Otherwise step to the vertex just before $x$ on $P(a)$, read from $a$.

The chain never repeats a vertex. The step is injective: the edge from the new vertex to $x$ lies
on exactly one piece, so the previous vertex is determined. And $a_i$ is never a step target,
since its edge to $x$ lies on the cycle and not on a path. So the chains are finite, and the
chains from $a_1$ and $a_2$ end at different vertices.

Where can a chain end?
- **At an odd vertex whose path avoids $x$.** Then:
  - open $C$ at the edge $a_i x$, so it becomes a path;
  - on each chain path, swap one edge at $x$ for the previous one;
  - extend the last path by its edge to $x$.

  This gives as many pieces but one cycle fewer, a contradiction.
- **At an even vertex $e$ off $C$.** Open $C$ at $a_i x$ and attach the edge $ex$ at $x$. The
  result is still a path, because $e \notin C$. Again one cycle fewer, a contradiction.
- So each chain ends at an **even vertex on $C$**. $\square$

**Corollary 1.2.** The even vertices of $C$ induce a graph in which every vertex has degree
$\ge 2$. Apply the lemma to each even $x \in C$. Such a graph contains a cycle, and all its vertices
are even: this contradicts the hypothesis. So the decomposition has no cycles. $\blacksquare$

## Lean status: fully verified (2026-12-02)

`lean/`, theorems `Gallai.pyber` (E-subgraph acyclic) and
`Gallai.pyber_of_cycles` (every cycle has an odd vertex), with Lemma 1.1 as
`Gallai.LDecomp.pyber_chain`. There is no `sorry`, and the only axioms are the standard three.

Differences from the paper, the same tricks as for Lovász:
- The chain is the closure of $\{a_i\}$ under the injective step, with no indices.
- Edge-disjointness of the exchanged pieces follows by counting edges.
- The cycle is first re-listed to start at $x$, so its two edges at $x$ are the list ends.
- Both exchanges are a single construction: the opened cycle absorbs $ex$ exactly when the chain
  stops at an even $e$.
- The "min degree $\ge 2$ means not a forest" step uses Mathlib's edge bound for acyclic graphs
  ($|E| + 1 \le |V|$) together with the handshake lemma.

Fan (2005, `fan-2005.pdf`) generalises this to E-subgraphs whose blocks are triangle-free with
maximum degree $\le 3$. Its proof needs a more elaborate "addible" machinery.
