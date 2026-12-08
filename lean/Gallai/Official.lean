import Gallai.CactusUpper
import Gallai.Lovasz
import Gallai.PyberMain
import Gallai.Converse
import Gallai.Converse

/-!
# Bridge to the official statement of Erdős Problem 583

The official Lean statement is `Erdos583.erdos_583` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/583.lean`, Apache-2.0):

```
theorem erdos_583 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊
```

We copy its two definitions verbatim (`IsPathSubgraph`, `IsDecomposition`) into the namespace
`Gallai.Official`, so this file does not depend on that repository, and prove:

* `Official.exists_iff_pathNumber_le`: such a family `D` with `D.card ≤ k` exists exactly when
  `pathNumber G ≤ k`. So `pathNumber` is the official notion.
* `Official.ceil_half`: `⌈n / 2⌉₊ = (n + 1) / 2`.
* `Official.statement_iff`: the official statement is equivalent to Gallai's conjecture phrased
  with `pathNumber`.
* The official conclusion for every connected graph covered by our theorems:
  at most one even-degree vertex (`erdos_583_of_one_even`), even vertices inducing a forest
  (`erdos_583_of_pyber`, Pyber 1996), and cacti (`erdos_583_of_cactus`).
* `gallaiConjecture_iff_pairings`: the conjecture as a statement about pairings at vertices.
-/

set_option linter.unusedSectionVars false

universe u

namespace Gallai.Official

open SimpleGraph Finset

/-- Verbatim from formal-conjectures (`Erdos583.IsPathSubgraph`): `H` is the subgraph traced
out by a path in `G`. -/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

/-- Verbatim from formal-conjectures (`SimpleGraph.IsDecomposition`): the members of `D` have
pairwise disjoint edge sets whose union is the edge set of `G`. -/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

/-- The official conclusion with bound `k`. -/
def HasPathDecomp {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧ D.card ≤ k

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two different paths of a decomposition share no edge. -/
theorem _root_.Gallai.PathDecomposition.eq_of_mem_edges (D : PathDecomposition G) {P Q : GPath G}
    (hP : P ∈ D.paths) (hQ : Q ∈ D.paths) {e : Sym2 V} (heP : e ∈ P.walk.edges)
    (heQ : e ∈ Q.walk.edges) : P = Q := by
  by_contra hne
  have hpw := (List.nodup_flatMap.mp D.nodup).2
  have : Std.Symm fun P Q : GPath G ↦ List.Disjoint P.walk.edges Q.walk.edges :=
    ⟨fun _ _ h ↦ h.symm⟩
  exact hpw.forall hP hQ hne heP heQ

/-- Our decompositions give official ones, with no more members than paths. -/
theorem _root_.Gallai.PathDecomposition.hasPathDecomp (D : PathDecomposition G) :
    HasPathDecomp G D.paths.length := by
  classical
  refine ⟨(D.paths.map fun P ↦ P.walk.toSubgraph).toFinset, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨P, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hH)
    exact ⟨P.s, P.t, P.walk, P.isPath, rfl⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hH₁)
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hH₂)
    rw [Function.onFun, Set.disjoint_left]
    intro e heP heQ
    rw [Walk.mem_edges_toSubgraph] at heP heQ
    exact hne (by rw [D.eq_of_mem_edges hP hQ heP heQ])
  · ext e
    simp only [Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
    constructor
    · rintro ⟨H, ⟨P, -, rfl⟩, he⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp he)
    · intro he
      obtain ⟨P, hP, heP⟩ := D.covers e he
      exact ⟨_, ⟨P, hP, rfl⟩, (Walk.mem_edges_toSubgraph _).mpr heP⟩
  · exact (List.toFinset_card_le _).trans (List.length_map _).le

/-- Official decompositions give ours, with as many paths as members. -/
theorem pathNumber_le_card {D : Finset G.Subgraph} (hpath : ∀ H ∈ D, IsPathSubgraph H)
    (hdec : IsDecomposition G D) : pathNumber G ≤ D.card := by
  classical
  have hg : ∀ H : D, ∃ P : GPath G, P.walk.toSubgraph = H.1 := fun H ↦ by
    obtain ⟨u, v, p, hp, h⟩ := hpath H.1 H.2
    exact ⟨⟨u, v, p, hp⟩, h.symm⟩
  choose g hg using hg
  have hedge : ∀ (H : D) (e : Sym2 V), e ∈ (g H).walk.edges ↔ e ∈ H.1.edgeSet := fun H e ↦ by
    rw [← Walk.mem_edges_toSubgraph, hg]
  let L := D.attach.toList.map g
  have hnodup : (L.flatMap fun P ↦ P.walk.edges).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun P _ ↦ P.isPath.edges_nodup, ?_⟩
    refine List.pairwise_map.mpr ((Finset.nodup_toList _).pairwise_of_forall_ne ?_)
    intro H₁ _ H₂ _ hne e he₁ he₂
    have hne' : H₁.1 ≠ H₂.1 := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hdec.1 H₁.2 H₂.2 hne') ((hedge H₁ e).mp he₁)
      ((hedge H₂ e).mp he₂)
  have hcov : ∀ e ∈ G.edgeSet, ∃ P ∈ L, e ∈ P.walk.edges := by
    intro e he
    rw [← hdec.2] at he
    simp only [Set.mem_iUnion, exists_prop] at he
    obtain ⟨H, hH, heH⟩ := he
    exact ⟨g ⟨H, hH⟩, List.mem_map.mpr ⟨⟨H, hH⟩, Finset.mem_toList.mpr (mem_attach _ _), rfl⟩,
      (hedge ⟨H, hH⟩ e).mpr heH⟩
  calc pathNumber G ≤ L.length := pathNumber_le ⟨L, hnodup, hcov⟩
    _ = D.card := by simp [L]

/-- **The bridge.** The official conclusion with bound `k` holds exactly when
`pathNumber G ≤ k`. -/
theorem hasPathDecomp_iff (k : ℕ) : HasPathDecomp G k ↔ pathNumber G ≤ k := by
  constructor
  · rintro ⟨D, hpath, hdec, hk⟩
    exact (pathNumber_le_card hpath hdec).trans hk
  · intro hk
    obtain ⟨D, hD⟩ := pathNumber_spec (G := G)
    obtain ⟨S, hpath, hdec, hS⟩ := D.hasPathDecomp
    exact ⟨S, hpath, hdec, hS.trans (hD.le.trans hk)⟩

/-- The official bound is `⌈n/2⌉ = (n + 1) / 2`. -/
theorem ceil_half (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
    omega
  · have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

/-- The official statement of Erdős Problem 583, for vertex types in universe `u`. -/
def Statement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊

/-- Gallai's conjecture in terms of `pathNumber`. -/
def GallaiConjecture : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → pathNumber G ≤ (Fintype.card V + 1) / 2

/-- The official statement is Gallai's conjecture about `pathNumber`. -/
theorem statement_iff : Statement.{u} ↔ GallaiConjecture.{u} := by
  constructor
  · intro h V _ _ G _ hG
    rw [← ceil_half, ← hasPathDecomp_iff]
    exact h V G hG
  · intro h V _ G hG
    classical
    rw [hasPathDecomp_iff, ceil_half]
    exact h V G hG

/-- Any graph with `pathNumber G ≤ ⌊n/2⌋` meets the official bound. -/
theorem hasPathDecomp_of_le_half (h : pathNumber G ≤ Fintype.card V / 2) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  rw [hasPathDecomp_iff, ceil_half]
  omega

/-- Erdős 583 (official form) for graphs with at most one even-degree vertex (Lovász 1968). -/
theorem erdos_583_of_one_even (h : ∀ u v, Even (G.degree u) → Even (G.degree v) → u = v) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine hasPathDecomp_of_le_half (pathNumber_le_of_one_even G ?_)
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact h u v hu hv

/-- Erdős 583 (official form) when the even-degree vertices induce a forest (Pyber 1996).
No connectivity needed. -/
theorem erdos_583_of_pyber (hF : (G.induce {v | Even (G.degree v)}).IsAcyclic) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  hasPathDecomp_of_le_half (pyber G hF)

/-- Erdős 583 (official form) for cacti other than a single cycle. -/
theorem erdos_583_of_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  hasPathDecomp_of_le_half (pathNumber_cactus_le_half hG hne)

/-- A graph whose edges form one cycle splits into two paths: one edge, and the rest. -/
theorem pathNumber_le_two_of_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hE : c.edges.toFinset = G.edgeFinset) : pathNumber G ≤ 2 := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ v _ h p =>
    have hp := (Walk.cons_isCycle_iff p h).mp hc
    let P1 : GPath G := ⟨u, v, h.toWalk, h.isPath_toWalk⟩
    let P2 : GPath G := ⟨v, u, p, hp.1⟩
    let D : PathDecomposition G :=
      { paths := [P1, P2]
        nodup := by simpa [P1, P2] using hc.edges_nodup
        covers := fun e he ↦ by
          have : e ∈ (Walk.cons h p).edges.toFinset := hE ▸ (mem_edgeFinset.mpr he)
          rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at this
          rcases this with rfl | h2
          · exact ⟨P1, by simp, by simp [P1]⟩
          · exact ⟨P2, by simp, h2⟩ }
    exact pathNumber_le D

/-- A graph with a cycle has at least 3 vertices. -/
theorem three_le_card_of_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    3 ≤ Fintype.card V := by
  have h1 := hc.three_le_length
  have h2 := hc.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h2
  omega

/-- Erdős 583 (official form) for a graph whose edges form one cycle: 2 ≤ ⌈n/2⌉ paths. -/
theorem erdos_583_of_cycle (hS : G.edgeFinset ∈ cycleSets G) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨u, c, hc, hE⟩ : IsCycleSet G G.edgeFinset := by simpa [cycleSets] using hS
  rw [hasPathDecomp_iff, ceil_half]
  have := pathNumber_le_two_of_cycle hc hE
  have := three_le_card_of_cycle hc
  omega

/-- Erdős 583 (official form) for every cactus, a single cycle included. -/
theorem erdos_583_of_cactus' (hG : IsCactus G) :
    HasPathDecomp G ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases hne : G.edgeFinset ∈ cycleSets G
  · exact erdos_583_of_cycle hne
  · exact erdos_583_of_cactus hG hne

/-- Gallai's conjecture as a statement about pairings at vertices (`pathNumber_isLeast`): every
connected graph has pairings with two breaks on every cycle and at most `2⌈n/2⌉` unpaired
ends. -/
theorem gallaiConjecture_iff_pairings : GallaiConjecture.{u} ↔
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
        ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount / 2 ≤ (Fintype.card V + 1) / 2 := by
  refine forall_congr' fun V ↦ ?_
  refine forall₂_congr fun _ _ ↦ forall_congr' fun G ↦ forall₂_congr fun _ _ ↦ ?_
  obtain ⟨⟨T, hT, hTk⟩, hmin⟩ := pathNumber_isLeast G
  constructor
  · intro h
    exact ⟨T, hT, hTk ▸ h⟩
  · rintro ⟨T', hT', hle⟩
    exact (hmin ⟨T', hT', rfl⟩).trans hle

end Gallai.Official
