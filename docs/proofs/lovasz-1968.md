# Lovász: ⌊n/2⌋ paths and cycles

Source: L. Lovász, "On covering of graphs", Theory of Graphs (Proc. Colloq. Tihany 1966),
Academic Press 1968, pp. 231–236; Theorem 1 and its proof are on pp. 231–234. This is our
write-up of that proof, made while preparing the Lean version (`lean/Gallai/Lovasz.lean` and
the files it imports). The two clarifications marked "(added)" are ours.

Context: [the README](../../README.md), [Cactus theorem](cactus-theorem.md).

## Statement

> **Theorem 1 (Lovász 1968).** A graph on $n$ vertices can be decomposed into at most
> $\lfloor n/2 \rfloor$ edge-disjoint paths and cycles.

The paper also notes:
- With $u$ odd and $g$ even vertices, $\lfloor n/2\rfloor = u/2 + \lfloor g/2\rfloor$. At least
  $u/2$ of the pieces are paths, since every odd vertex is a path end. If $g \le 1$ there is
  room for no cycle at all, so **Gallai holds when at most one vertex is even**.
- Lovász does not know whether $u/2$ paths plus $\lfloor g/2\rfloor$ cycles always suffice. The
  case $u = 0$ is Hajós's conjecture.
- **Theorem 2** (corollary): with $g \ge 1$ even vertices, $u/2 + g - 1$ *paths* suffice. Hang a
  new pendant vertex on all but one even vertex. Then only one vertex is even, so Theorem 1
  gives only paths.

## Proof

Let $\sigma(G)$ be the number of non-isolated vertices. We prove the stronger claim: **$G$
decomposes into at most $\lfloor\sigma(G)/2\rfloor$ paths and cycles.** The proof is by
induction on
$$\lambda(G) = 2|E(G)| - \sigma(G).$$

**Base, $\lambda \le 0$.** Each non-isolated vertex has degree at least 1, so
$2|E| = \sum \deg \ge \sigma$. With $\lambda \le 0$ every non-isolated vertex has degree exactly
1, so $G$ is a matching. Take each edge as its own path: $|E| = \sigma/2$ pieces.

**Step.** Assume $\lambda(G) > 0$.

*Step 1: find a graph $G_1$ with a non-isolated even vertex $y$, such that $G_1$ has a good
decomposition (at most $\lfloor\sigma(G_1)/2\rfloor$ pieces) if and only if $G$ does.*

- **Case A: every even vertex is isolated.** Since $\lambda > 0$, some vertex $x$ has degree at
  least 2, hence at least 3. Subdivide an edge $xz$ with a new vertex $y$, and call the result
  $G_1$. Then $\sigma(G)$ is even (all its non-isolated vertices are odd), so
  $\lfloor\sigma(G_1)/2\rfloor = \lfloor(\sigma+1)/2\rfloor = \sigma/2$.
  - From $G$ to $G_1$: subdivide the piece that contains $xz$.
  - From $G_1$ to $G$: every non-isolated vertex other than $y$ is odd, so it is a path end.
    That is $\sigma$ ends among at most $\sigma/2$ paths, so $y$ is not an end. The piece
    through $y$ uses $x\,y\,z$ consecutively, and we contract it back to the edge $xz$.
- **Case B: some non-isolated vertex $y$ is even.** Take $G_1 = G$, and let $x$ be a neighbour of
  $y$.

*Step 2: delete.* Let $G'$ be $G_1$ without the edges from $x$ to the **even** vertices of $G_1$.
Then $\lambda(G') < \lambda(G)$:
- Case A: the edge count is unchanged and $\sigma$ goes up by one.
- Case B: at least the edge $xy$ goes, and $\sigma$ drops by at most 1, since only $x$ can become
  isolated. The even neighbours had degree at least 2.

By induction, $G'$ has a decomposition $\Sigma$ with at most
$\lfloor\sigma(G')/2\rfloor \le \lfloor s/2\rfloor$ pieces, where $s = \sigma(G_1)$.

*Step 3: reroute around $x$.* Let $H$ be the set of neighbours of $x$ in $G_1$, and
$a_1,\dots,a_k$ its even members. **Every vertex of $H$ is odd in $G'$**: the even ones each lost
one edge, and the odd ones kept theirs. So each $a \in H$ is the end of some path of $\Sigma$.

- **(added) Choosing the paths:** fix one such path $U(a)$ for each $a \in H$, oriented to start
  at $a$. The choice must depend only on the vertex $a$, because the injectivity argument below
  relies on that.

Chains: $a_{i,0} = a_i$. If $U(a_{i,\mu})$ goes through $x$, let $a_{i,\mu+1}$ be the vertex just
before $x$ on it; this is a neighbour of $x$, so it lies in $H$. Otherwise the chain stops.

- $a_{i,\mu}$ is adjacent to $x$ **in $G'$** exactly when $\mu \ge 1$.
- **Injectivity: if $a_{i,\mu} = a_{j,\nu}$ then $i = j$ and $\mu = \nu$.** Say $\mu \le \nu$.
  - If $\mu = 0$, then $a_{j,\nu}$ is not adjacent to $x$ in $G'$, so $\nu = 0$ and $i = j$.
  - If $\mu \ge 1$, let $W$ be the piece containing the edge $a_{i,\mu}x$. Then
    $W = U(a_{i,\mu-1}) = U(a_{j,\nu-1})$. Walking along $W$ from $x$ through $a_{i,\mu}$ to its
    end gives $a_{i,\mu-1} = a_{j,\nu-1}$. Repeating this gives $a_{i,0} = a_{j,\nu-\mu}$, and the
    $\mu = 0$ case finishes it.

So the chains are finite and visit distinct vertices. Let $H'$ be the set of all $a_{i,\mu}$.

*Step 4: the new decomposition.* Map each piece $V$ of $\Sigma$ to a piece $f(V)$ of $G_1$. If
$V$ is not of the form $U(a)$ with $a \in H'$, set $f(V) = V$. Otherwise there are four cases:

| | one end in $H'$ (i) | both ends in $H'$ (ii): $a_{i,\mu}$ and $a_{j,\nu}$ |
|---|---|---|
| **(a) goes through $x$** | (1) add $a_{i,\mu}x$, drop $a_{i,\mu+1}x$: a path | (2) add $a_{i,\mu}x, a_{j,\nu}x$, drop $a_{i,\mu+1}x, a_{j,\nu+1}x$: a path |
| **(b) avoids $x$** | (3) add $a_{i,\mu}x$: a path | (4) add $a_{i,\mu}x, a_{j,\nu}x$: a **cycle** |

- **(added) What "both ends in $H'$" means:** the piece is $U(a)$ for both of its end vertices.
- In (1): $U = a_{i,\mu} \dots a_{i,\mu+1}\, x\, Q$ becomes
  $a_{i,\mu+1} \dots a_{i,\mu}\, x\, Q$. The tail $Q$ may be empty if $x$ is the end.

Each edge $ax$ with $a \in H'$ is covered by $f(U(a))$ alone. For $a = a_{i,\mu}$ with
$\mu \ge 1$, it was dropped from $U(a_{i,\mu-1})$. Every other edge stays where it was.

So $G_1$ has a decomposition with $|\Sigma| \le \lfloor s/2\rfloor$ pieces, and by Step 1 so does
$G$. Finally $\sigma \le n$. $\blacksquare$

## Lean status: fully verified (2026-12-02)

`lean/`, theorem `Gallai.lovasz` (at most $\lfloor n/2\rfloor$ paths and cycles),
`Gallai.lovasz_sigma` (at most $\sigma/2$), and the corollary `Gallai.pathNumber_le_of_one_even`
(**Gallai holds for every graph with at most one even vertex**). There is no `sorry`, and the
only axioms are Lean's standard three.

The formal proof differs from the paper in three simplifications:
1. **No chains.** Instead of the indexed chains $a_{i,\mu}$, take $H'$ = the smallest set that
   contains $a_1,\dots,a_k$ and is closed under "the vertex just before $x$ on $U(a)$".
   - All that's needed is that this step map is injective (the paper's injectivity argument,
     one step at a time). It never matters that chains end.
   - The new pieces are edge-disjoint by counting: they cover every edge, and in total they
     have exactly $|E|$ edges ($+1$ for each $a \in H'$ whose path avoids $x$; that's
     $|H'| - |H' \setminus R| = |R|$ of them).
2. **Case A by a pendant, not a subdivision.** Hang a new vertex $w$ on $z$ instead of
   subdividing $xz$. Deleting the edges from $x$ to even vertices then removes exactly $xz$, so
   the graph we recurse on, $G - xz + zw$, is Lovász's $G_1 - xy$ with $w$ in place of $y$.
   Afterwards there is nothing to contract: just drop the edge $zw$ from the path that ends at
   $w$. A degree-1 vertex can only be a path end.
3. Paths and cycles are vertex lists during the surgery, and walks only at the very end.

**Theorem 2 is verified too** (`Gallai.lovasz_paths`, file `LovaszPaths.lean`). With $u$ odd
and $g \ge 1$ even vertices, $u/2 + g - 1$ paths suffice. Corollary
`Gallai.pathNumber_le_card_sub_one`: every graph splits into at most $n - 1$ paths.
- The formal proof hangs the pendants one at a time, by induction on $g$.
- With $g = 1$: Theorem 1 gives $\lfloor n/2\rfloor = u/2$ pieces. The $u$ odd vertices already
  need $u/2$ paths, so no piece is a cycle.
- Step: a pendant on an even vertex $z$ makes both $z$ and the new vertex odd. So $g$ drops by 1
  and $u$ grows by 2, which gives the same bound. Dropping the pendant edge afterwards leaves
  paths as paths.
