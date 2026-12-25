# Gallai's path decomposition conjecture (Erdős #583)

> Every connected graph on *n* vertices splits into at most ⌈*n*/2⌉ edge-disjoint paths.

This repository collects machine-checked proofs (Lean 4 + Mathlib) of classical partial results,
and an exhaustive computer search over small graphs. We also check the stronger form asked by
Bonamy and Perrett: at most ⌊*n*/2⌋ paths, unless the graph is an odd semi-clique
(K<sub>2k+1</sub> minus at most k − 1 edges).

Problem page: [erdosproblems.com/583](https://www.erdosproblems.com/583). The official Lean
statement is `Erdos583.erdos_583` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/583.lean).

## Proved in Lean

Everything below builds with no `sorry`. `#print axioms` lists only `propext`,
`Classical.choice` and `Quot.sound`. `pathNumber G` is the least number of edge-disjoint paths
covering every edge of `G`, and `pcNumber G` the same for paths and cycles.

| Result | Lean | File |
|---|---|---|
| p(G) ≥ (odd-degree vertices)/2, for every graph | | `Decomposition.lean` |
| Forests: p = odd/2 | | `Forest.lean` |
| **Cacti** (other than a single cycle): p = odd/2 + h, hence p ≤ ⌊n/2⌋ | `pathNumber_cactus`, `pathNumber_cactus_le_half` | `Cactus.lean`, `CactusUpper.lean` |
| **p(G) as a pairing problem**: p(G) is the least (unpaired ends)/2 over pairings at the vertices with two breaks on every cycle | `pathNumber_isLeast` | `Transitions.lean`, `Converse.lean` |
| **Lovász 1968, Theorem 1**: every graph is at most ⌊n/2⌋ paths and cycles | `lovasz`, `lovasz_sigma` | `Lovasz.lean` |
| **Gallai for graphs with at most one even-degree vertex** | `pathNumber_le_of_one_even` | `Lovasz.lean` |
| **Lovász 1968, Theorem 2**: with u odd and g ≥ 1 even vertices, at most u/2 + g − 1 paths; so every graph is at most n − 1 paths | `lovasz_paths`, `pathNumber_le_card_sub_one` | `LovaszPaths.lean` |
| **Pyber 1996**: if the even-degree vertices induce a forest (every cycle has an odd-degree vertex), at most ⌊n/2⌋ paths | `pyber`, `pyber_of_cycles` | `Pyber.lean`, `PyberMain.lean` |
| **Bridge to the official statement** `Erdos583.erdos_583` of formal-conjectures: its conclusion with bound k holds iff p(G) ≤ k, so the official statement is equivalent to Gallai's conjecture about p(G) and to the pairing form. The results above are restated in the official form, cacti including a single cycle | `hasPathDecomp_iff`, `statement_iff`, `gallaiConjecture_iff_pairings`, `erdos_583_of_one_even`, `erdos_583_of_pyber`, `erdos_583_of_cactus'` | `Official.lean` |
| **Gluing at a cut vertex**: if G = B ∪ R with B ∩ R = {v}, p(G) is the least combined count over pairings of B and R, ends at v joined across | `Glue.pathNumber_glue` | `Glue.lean` |
| **Block lower bound at a cut vertex**: p(B ∪ R) ≥ odd/2 + c<sub>v</sub>(B) + c<sub>v</sub>(R), with c the rooted cost of a side | `Sep.pathNumber_ge`, `pathNumber_eq_rootedCost` | `BlockBound.lean` |
| **Pendant leaves at a vertex**: L ≥ deg v leaves at v give p = ⌈(oi + L)/2⌉ + c<sub>v</sub>(B) exactly | `pathNumber_leaves` | `Leaves.lean` |
| **Exactness at a cut vertex**: the bound above is attained iff each side's demand at v (fewest ends there at least cost) is at most the other side's degree at v, plus 1 if v is odd | `Sep.pathNumber_eq_iff` | `CutExact.lean` |

The bound p ≤ ⌊n/2⌋ for cacti already follows from published results (cacti are 2-degenerate,
planar and of treewidth ≤ 2). The exact formula p = odd/2 + h extends the classical tree result
p = odd/2 by one path per hanging cycle (a cycle with exactly one vertex of degree ≥ 3). Special
cases are known: unicyclic graphs (Arumugam–Suresh Suseela 1998) and maximum degree 3
(Masařík–Włodarczyk–Yıldız 2026). Arumugam–Sahul Hamid–Abraham
([J. Discrete Math. 2013](https://doi.org/10.1155/2013/721051)), which studies this parameter as
the *acyclic path decomposition number* π<sub>a</sub>, has only trees, unicyclic graphs and
cycles sharing one vertex. We have not found the general formula in the literature. The pairing characterisation holds for every graph and is
the tool behind the cactus proof. Lovász 1968 and Pyber 1996 have also been formalised,
independently, in [truth-mines/gallai-path-decomposition](https://github.com/truth-mines/gallai-path-decomposition)
(Lean 4.35); as far as we know, the cactus theorem, the pairing characterisation and the
cut-vertex results have not.

Paper versions of the proofs are in [`docs/proofs/`](docs/proofs/): the cactus theorem, and our
write-ups of Lovász's and Pyber's proofs. Where the Lean proofs differ from the papers (pieces as
vertex lists, rerouting without Lovász's indexed chains, a pendant vertex where Lovász subdivides
an edge), [`lean/ROADMAP.md`](lean/ROADMAP.md) explains why.

The cut-vertex results come from [`583/explore/BLOCKS.md`](583/explore/BLOCKS.md). It also has a
**block formula**, not yet in Lean: p(G) − odd(G)/2 is the minimum, over the numbers of path
ends each block puts at each cut vertex, of the blocks' costs plus a penalty for ends that cannot
be paired across blocks. By computer it equals the exact path number of all 4,796 connected
outerplanar graphs with n ≤ 9.

## Computer search

The Rust verifier in `583/rs` enumerates graphs with nauty's `geng` and searches for a path
decomposition of each. A randomised greedy runs first, with exhaustive search as a fallback, and
every decomposition it reports can be checked independently (`583/gallai.py` has a separate
checker). Per-slice outputs for n ≤ 10 are committed under `583/rs/results/`; for the larger runs
(n = 11 and the Eulerian runs, several GB) only the totals (`results/*/SUMMARY`) are, and the
runs can be repeated with the commands below.

| Graphs | Count | Result |
|---|---|---|
| all connected, n ≤ 8 | 12,113 | only 7 need more than ⌊n/2⌋ paths, all odd semi-cliques |
| all connected, n = 9 | 261,080 | all pass; exactly 9 need 5 paths, all odd semi-cliques |
| all connected, n = 10 | 11,716,571 | all split into ≤ 5 paths |
| all connected, n = 11 | 1,006,700,565 | all pass; exactly 20 need 6 paths, all odd semi-cliques |
| connected Eulerian (every degree even), n = 12 | 226,326,795 | all split into ≤ 6 paths |
| connected Eulerian, n = 13 | 34,214,478,949 | all pass; exactly 4 need 7 paths: K<sub>13</sub> and K<sub>13</sub> minus a C<sub>3</sub>, C<sub>4</sub> or C<sub>5</sub>, the only Eulerian odd semi-cliques on 13 vertices |
| K<sub>n</sub> minus few edges, n = 13–22 | 371,092 | all pass |

Eulerian graphs are the hardest case for this conjecture: the known general results draw their
strength from odd-degree vertices, and here there are none.

## Related work

Our literature check, not yet verified against every source:

- Gallai's ⌈n/2⌉ form is published to n = 11 ("On Computing the Path Number of a Graph", ENTCS
  2019, by integer programming; also bipartite graphs to 16 and regular graphs to 14 vertices). It
  is also on the Erdős #583 forum, in
  [Darrenus/erdos583-gallai](https://github.com/Darrenus/erdos583-gallai), and in a submission to
  [Erdős Problem a Day](https://erdosproblemaday.com/submission/mpxvm5) (30 Nov 2026) with the
  same n ≤ 11 counts as ours.
- [thefullnacho/gallai-n12](https://github.com/thefullnacho/gallai-n12) reports all
  164,059,830,476 connected graphs on 12 vertices, checked with two independent deciders
  (November 2026). That covers our Eulerian n = 12 run.
- Erdős Problem a Day collects further (AI-assisted, partly Lean-checked) partial results on
  [its #583 page](https://erdosproblemaday.com/problem/583): complete multipartite graphs,
  graphs with many universal vertices, cut-dense graphs, and J. Williams's notes
  ([gallaiatlas.com](https://gallaiatlas.com)) with a ⌊131n/200⌋ bound for all graphs and
  ⌊n/2⌋ for graphs whose blocks have maximum degree ≤ 9.
- Bonamy–Perrett settle maximum degree ≤ 5. Zhang–Liu–Hong
  ([arXiv:2611.21673](https://arxiv.org/abs/2611.21673)) prove ⌊n/2⌋ for every connected
  K<sub>5</sub>-minor-free graph except K<sub>3</sub> and K<sub>5</sub> − e. So a counterexample
  needs a K<sub>5</sub> minor and a vertex of degree ≥ 6.
- Chu–Fan–Zhou (Discrete Math. 2026) study the path number of odd semi-cliques, the exceptions
  above.

What may be new here: the ⌊n/2⌋ form with its exact semi-clique exceptions for all graphs at
n = 9 and 11, the Eulerian run at n = 13, the exact cactus formula, the pairing characterisation
and the cut-vertex (block) results, and their Lean proofs.

## Getting started

**Lean proofs** (`lean/`), Lean 4 v4.36.0 with Mathlib (both pinned):

```sh
cd lean
lake exe cache get              # prebuilt Mathlib, saves an hour of compiling
lake build                      # everything
lake env lean Gallai/Cactus.lean   # one file, seconds
```

Install `elan` first: with Nix, `nix profile add nixpkgs#elan`; otherwise see
[leanprover/elan](https://github.com/leanprover/elan). To check a theorem has no gaps, add
`#print axioms Gallai.lovasz` to a file and run it.

**Verifier** (`583/rs`), Rust plus nauty:

```sh
nix shell nixpkgs#nauty nixpkgs#cargo nixpkgs#rustc   # or install nauty (geng) and Rust
cd 583/rs
cargo build --release
mv results/n9 results/n9-ours   # our results are committed; move them to rerun from scratch
./run.sh 9                      # all connected 9-vertex graphs, about a second on 16 cores
```

It should print `graphs=261080 ok=261071 semi=9 fail=0`.
`./run.sh n [slices jobs first last]` is resumable (finished slices are skipped), and its slice
ranges can be split across machines. `./run-euler.sh n` runs the Eulerian graphs only. Results land in `results/`, and
`results/*/SUMMARY` holds the totals.

**Python prototype** (`583/gallai.py`): exact path numbers for small graphs, plus a certificate
checker independent of the Rust code:

```sh
geng -cq 7 | python3 583/gallai.py exact
```

## Layout

```
lean/            Lean 4 proofs (Gallai/*.lean) and ROADMAP.md
583/rs/          Rust verifier, run scripts, result summaries
583/gallai.py    Python prototype and certificate checker
583/walecki/     experiments on Walecki-style labellings for near-cliques
```

## License

Apache-2.0, the same as Mathlib and formal-conjectures. See [`LICENSE`](LICENSE).
