import Gallai.Decomposition

/-!
# Decompositions into paths and cycles (towards Lovász 1968)

Lovász (1968): the edges of every graph on `n` vertices split into at most `⌊n/2⌋` paths and
cycles. This file has the setting and the easy half:
* `PCDecomposition`, `pcNumber` (fewest paths and cycles);
* `pcNumber_le_pathNumber`: a path decomposition is one;
* `card_odd_div_two_le_pcNumber`: cycles have no ends, so `odd/2 ≤ pcNumber` still holds;
* `half_le_pcNumber`: with at most one even vertex this is `⌊n/2⌋ ≤ pcNumber`, so Lovász's
  bound is sharp there.

The upper bound (Lovász's theorem itself) is not proven yet; see `ROADMAP.md`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A cycle in `G`, packaged with its base vertex. -/
structure GCycle where
  /-- base vertex -/
  u : V
  /-- the closed walk -/
  walk : G.Walk u u
  isCycle : walk.IsCycle

/-- Paths and cycles whose edges partition `E(G)`. -/
structure PCDecomposition where
  /-- the paths -/
  paths : List (GPath G)
  /-- the cycles -/
  cycles : List (GCycle G)
  nodup : ((paths.flatMap fun P ↦ P.walk.edges) ++ cycles.flatMap fun C ↦ C.walk.edges).Nodup
  covers : ∀ e ∈ G.edgeSet, (∃ P ∈ paths, e ∈ P.walk.edges) ∨ ∃ C ∈ cycles, e ∈ C.walk.edges

variable {G}

namespace PCDecomposition

variable (D : PCDecomposition G)

/-- The number of pieces. -/
def size : ℕ := D.paths.length + D.cycles.length

/-- All edges, as one list (no duplicates). -/
def edgeList : List (Sym2 V) :=
  (D.paths.flatMap fun P ↦ P.walk.edges) ++ D.cycles.flatMap fun C ↦ C.walk.edges

theorem mem_edgeList_iff (e : Sym2 V) : e ∈ D.edgeList ↔ e ∈ G.edgeSet := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨P, -, hP⟩ := List.mem_flatMap.mp h
      exact P.walk.edges_subset_edgeSet hP
    · obtain ⟨C, -, hC⟩ := List.mem_flatMap.mp h
      exact C.walk.edges_subset_edgeSet hC
  · intro h
    rcases D.covers e h with ⟨P, hP, he⟩ | ⟨C, hC, he⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP, he⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨C, hC, he⟩)

/-- Degree of `x` = path edges at `x` plus cycle edges at `x`. -/
theorem degree_eq_sum (x : V) :
    G.degree x = (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum +
      (D.cycles.map fun C ↦ C.walk.edges.countP fun e ↦ x ∈ e).sum := by
  have h1 : (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum +
      (D.cycles.map fun C ↦ C.walk.edges.countP fun e ↦ x ∈ e).sum =
      D.edgeList.countP fun e ↦ x ∈ e := by
    simp [edgeList, List.countP_append, List.countP_flatMap, Function.comp_def]
  have hn : D.edgeList.Nodup := D.nodup
  have hfin : D.edgeList.toFinset = G.edgeFinset := by
    ext e; simp [mem_edgeList_iff]
  rw [h1, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← hfin,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter]
  simp

/-- An odd vertex is an end of some path: cycles meet every vertex an even number of times. -/
theorem exists_end_of_odd {x : V} (hx : Odd (G.degree x)) :
    ∃ P ∈ D.paths, P.s ≠ P.t ∧ (x = P.s ∨ x = P.t) := by
  rw [D.degree_eq_sum x] at hx
  by_contra hne
  push Not at hne
  have hp : Even (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum := by
    refine even_list_sum _ fun n hn ↦ ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hn
    rw [P.isPath.isTrail.even_countP_edges_iff]
    intro hst
    exact hne P hP hst
  have hc : Even (D.cycles.map fun C ↦ C.walk.edges.countP fun e ↦ x ∈ e).sum := by
    refine even_list_sum _ fun n hn ↦ ?_
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp hn
    rw [C.isCycle.isTrail.even_countP_edges_iff]
    intro h
    exact absurd rfl h
  exact (Nat.not_even_iff_odd.mpr hx) (hp.add hc)

/-- **Counting lower bound**: every odd vertex is a path end. -/
theorem card_odd_le : oddCount G ≤ 2 * D.paths.length := by
  have hsub : ({v | Odd (G.degree v)} : Finset V) ⊆
      (D.paths.flatMap fun P ↦ [P.s, P.t]).toFinset := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨P, hP, -, hxP⟩ := D.exists_end_of_odd hx
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨P, hP, hxP⟩
  calc oddCount G ≤ (D.paths.flatMap fun P ↦ [P.s, P.t]).toFinset.card := card_le_card hsub
    _ ≤ (D.paths.flatMap fun P ↦ [P.s, P.t]).length := List.toFinset_card_le _
    _ = 2 * D.paths.length := by
      simp [List.length_flatMap, mul_comm]

end PCDecomposition

/-- A path decomposition is a path-and-cycle decomposition without cycles. -/
def PathDecomposition.toPC (D : PathDecomposition G) : PCDecomposition G where
  paths := D.paths
  cycles := []
  nodup := by simpa using D.nodup
  covers e he := Or.inl (D.covers e he)

variable (G) in
/-- The fewest paths and cycles in a decomposition of `G`. -/
noncomputable def pcNumber : ℕ := sInf {k | ∃ D : PCDecomposition G, D.size = k}

theorem pcNumber_le (D : PCDecomposition G) : pcNumber G ≤ D.size :=
  Nat.sInf_le ⟨D, rfl⟩

theorem pcNumber_spec : ∃ D : PCDecomposition G, D.size = pcNumber G := by
  obtain ⟨D, -⟩ := pathNumber_spec (G := G)
  have h : D.toPC.size ∈ {k | ∃ D' : PCDecomposition G, D'.size = k} := ⟨D.toPC, rfl⟩
  exact Nat.sInf_mem ⟨_, h⟩

/-- Cycles are allowed, so it can only get smaller. -/
theorem pcNumber_le_pathNumber : pcNumber G ≤ pathNumber G := by
  obtain ⟨D, hD⟩ := pathNumber_spec (G := G)
  have := pcNumber_le D.toPC
  simp only [PCDecomposition.size, PathDecomposition.toPC, List.length_nil, add_zero] at this
  omega

/-- **Lower bound** `odd/2 ≤ pcNumber`: cycles do not help odd vertices. -/
theorem card_odd_div_two_le_pcNumber : oddCount G / 2 ≤ pcNumber G := by
  obtain ⟨D, hD⟩ := pcNumber_spec (G := G)
  have := D.card_odd_le
  simp only [PCDecomposition.size] at hD
  omega

/-- **Sharpness of Lovász's bound**: with at most one even vertex, `⌊n/2⌋ ≤ pcNumber`. -/
theorem half_le_pcNumber (h : #({v | Even (G.degree v)} : Finset V) ≤ 1) :
    Fintype.card V / 2 ≤ pcNumber G := by
  have hsplit : #({v | Even (G.degree v)} : Finset V) + oddCount G = Fintype.card V := by
    rw [oddCount, ← card_univ, ← card_filter_add_card_filter_not
      (s := univ) (p := fun v ↦ Even (G.degree v))]
    congr 2
    ext v; simp [Nat.not_even_iff_odd]
  have heven : Even (oddCount G) := G.even_card_odd_degree_vertices
  have := card_odd_div_two_le_pcNumber (G := G)
  obtain ⟨k, hk⟩ := heven
  omega

/-! ### Lovász's induction: setting and base case

Paper: vault `Proofs/Lovász paths and cycles.md`. Claim: `pcNumber G ≤ σ(G) / 2` with `σ` the
number of non-isolated vertices, by induction on `λ(G) = 2|E| − σ(G)`. -/

variable (G) in
/-- `σ(G)`: the number of non-isolated vertices. -/
def sigma : ℕ := #{v | G.degree v ≠ 0}

theorem sigma_le_card : sigma G ≤ Fintype.card V := card_le_univ _

/-- Every edge on its own: a path decomposition with `|E|` paths. -/
theorem exists_decomposition_card_edges :
    ∃ D : PathDecomposition G, D.paths.length = #G.edgeFinset := by
  choose f hf using fun e : G.edgeSet ↦ exists_single e.1 e.2
  refine ⟨⟨(univ : Finset G.edgeSet).toList.map f, ?_, ?_⟩, ?_⟩
  · have : ((univ : Finset G.edgeSet).toList.map f).flatMap (fun P ↦ P.walk.edges) =
        (univ : Finset G.edgeSet).toList.map Subtype.val := by
      simp [List.flatMap_map, hf]
    rw [this]
    exact (nodup_toList _).map Subtype.val_injective
  · intro e he
    exact ⟨f ⟨e, he⟩, List.mem_map.mpr ⟨⟨e, he⟩, by simp, rfl⟩, by simp [hf]⟩
  · simp [edgeFinset_card]

theorem pathNumber_le_card_edges : pathNumber G ≤ #G.edgeFinset := by
  obtain ⟨D, hD⟩ := exists_decomposition_card_edges (G := G)
  exact hD ▸ pathNumber_le D

/-- **Base case** (`λ ≤ 0`): then `G` is a matching, one path per edge. -/
theorem pcNumber_le_of_lambda_nonpos (h : 2 * #G.edgeFinset ≤ sigma G) :
    pcNumber G ≤ sigma G / 2 := by
  have := (pcNumber_le_pathNumber (G := G)).trans (pathNumber_le_card_edges (G := G))
  omega

end Gallai
