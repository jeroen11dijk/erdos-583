import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Path decompositions

A *path decomposition* of a finite simple graph `G` is a list of paths of `G` whose edges
partition the edge set of `G`. The *path number* `pathNumber G` is the fewest paths in one.

Main results (all proven):
* `PathDecomposition.degree_eq_sum`: the degree of `x` is the sum over the paths of the number
  of path edges at `x`.
* `PathDecomposition.exists_end_of_odd`: an odd vertex is an end of some (non-trivial) path.
* `PathDecomposition.card_odd_le`: `#odd ≤ 2 * #paths` (the counting lower bound).
* `card_odd_div_two_le_pathNumber`: `#odd / 2 ≤ pathNumber G`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A path in `G`, packaged with its two end vertices. -/
structure GPath where
  /-- start vertex -/
  s : V
  /-- end vertex -/
  t : V
  /-- the underlying walk -/
  walk : G.Walk s t
  isPath : walk.IsPath

/-- A list of paths whose edges partition `E(G)`: no edge is used twice, every edge is used. -/
structure PathDecomposition where
  /-- the paths -/
  paths : List (GPath G)
  nodup : (paths.flatMap fun P ↦ P.walk.edges).Nodup
  covers : ∀ e ∈ G.edgeSet, ∃ P ∈ paths, e ∈ P.walk.edges

/-- The number of odd-degree vertices. -/
def oddCount : ℕ := #{v | Odd (G.degree v)}

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem even_list_sum (l : List ℕ) (h : ∀ n ∈ l, Even n) : Even l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun n hn ↦ h n (by simp [hn]))

namespace PathDecomposition

variable (D : PathDecomposition G)

/-- All edges of the decomposition, as one list (no duplicates). -/
def edgeList : List (Sym2 V) := D.paths.flatMap fun P ↦ P.walk.edges

theorem mem_edgeList_iff (e : Sym2 V) : e ∈ D.edgeList ↔ e ∈ G.edgeSet := by
  constructor
  · intro h
    obtain ⟨P, -, hP⟩ := List.mem_flatMap.mp h
    exact P.walk.edges_subset_edgeSet hP
  · intro h
    obtain ⟨P, hP, he⟩ := D.covers e h
    exact List.mem_flatMap.mpr ⟨P, hP, he⟩

theorem edgeList_toFinset : D.edgeList.toFinset = G.edgeFinset := by
  ext e
  simp [mem_edgeList_iff]

/-- Degree of `x` = sum over the paths of the number of path edges at `x`. -/
theorem degree_eq_sum (x : V) :
    G.degree x = (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum := by
  have h1 : (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum =
      D.edgeList.countP fun e ↦ x ∈ e := by
    simp [edgeList, List.countP_flatMap, Function.comp_def]
  have hn : D.edgeList.Nodup := D.nodup
  rw [h1, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← D.edgeList_toFinset,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter]
  simp

/-- An odd vertex is an end of some path with two distinct ends. -/
theorem exists_end_of_odd {x : V} (hx : Odd (G.degree x)) :
    ∃ P ∈ D.paths, P.s ≠ P.t ∧ (x = P.s ∨ x = P.t) := by
  rw [D.degree_eq_sum x] at hx
  by_contra hne
  push Not at hne
  have : Even (D.paths.map fun P ↦ P.walk.edges.countP fun e ↦ x ∈ e).sum := by
    refine even_list_sum _ fun n hn ↦ ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hn
    rw [P.isPath.isTrail.even_countP_edges_iff]
    intro hst
    exact hne P hP hst
  exact (Nat.not_even_iff_odd.mpr hx) this

/-- **Counting lower bound.** Every odd vertex is a path end, and each path has two ends. -/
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

/-! ### Counting path ends -/

/-- All path ends, with multiplicity: each path with two distinct ends contributes both. -/
def endList : List V := D.paths.flatMap fun P ↦ if P.s ≠ P.t then [P.s, P.t] else []

/-- `ends x`: how many paths end at `x`. -/
def ends (x : V) : ℕ := D.endList.count x

theorem endList_length_le : D.endList.length ≤ 2 * D.paths.length := by
  rw [endList, List.length_flatMap]
  have : ∀ P ∈ D.paths, (if P.s ≠ P.t then [P.s, P.t] else []).length ≤ 2 := by
    intro P _; split_ifs <;> simp
  calc (D.paths.map fun P ↦ (if P.s ≠ P.t then [P.s, P.t] else []).length).sum
      ≤ (D.paths.map fun _ ↦ 2).sum := List.sum_le_sum (by simpa using this)
    _ = 2 * D.paths.length := by simp [mul_comm]

theorem mem_endList_iff (x : V) :
    x ∈ D.endList ↔ ∃ P ∈ D.paths, P.s ≠ P.t ∧ (x = P.s ∨ x = P.t) := by
  simp only [endList, List.mem_flatMap]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  split_ifs with h <;> simp [h]

theorem sum_ends : ∑ x, D.ends x = D.endList.length := by
  calc ∑ x, D.ends x = ∑ x, (D.endList : Multiset V).count x := by simp [ends]
    _ = ∑ x ∈ (D.endList : Multiset V).toFinset, (D.endList : Multiset V).count x :=
        (Finset.sum_subset (subset_univ _) fun x _ hx ↦
          by simpa using List.count_eq_zero_of_not_mem (by simpa using hx)).symm
    _ = D.endList.length := by simp

omit [Fintype V] [DecidableRel G.Adj] in
/-- Per path: ends at `x` have the parity of the path edges at `x`. -/
theorem count_ends_mod_two (P : GPath G) (x : V) :
    (if P.s ≠ P.t then [P.s, P.t] else []).count x % 2 =
      (P.walk.edges.countP fun e ↦ x ∈ e) % 2 := by
  have hpar := P.isPath.isTrail.even_countP_edges_iff x
  rw [Nat.even_iff] at hpar
  by_cases hst : P.s = P.t
  · have h0 : (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 0 := hpar.mpr fun h ↦ absurd hst h
    rw [if_neg (not_not.mpr hst), h0]
    simp
  · rw [if_pos hst]
    have hst' : P.t ≠ P.s := Ne.symm hst
    by_cases hs : x = P.s
    · have h1 : (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 1 := by
        have : ¬ (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 0 := fun h ↦ (hpar.mp h hst).1 hs
        omega
      rw [h1, hs]
      simp [List.count_cons, hst']
    · by_cases ht : x = P.t
      · have h1 : (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 1 := by
          have : ¬ (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 0 := fun h ↦ (hpar.mp h hst).2 ht
          omega
        rw [h1, ht]
        simp [List.count_cons, hst]
      · have h0 : (P.walk.edges.countP fun e ↦ x ∈ e) % 2 = 0 := hpar.mpr fun _ ↦ ⟨hs, ht⟩
        rw [h0]
        simp [Ne.symm hs, Ne.symm ht]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_mod_two {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a % 2 = g a % 2) :
    (l.map f).sum % 2 = (l.map g).sum % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, h a (by simp), ih (fun b hb ↦ h b (by simp [hb])), ← Nat.add_mod]

/-- Ends at `x` have the parity of the degree of `x`. -/
theorem ends_mod_two (x : V) : D.ends x % 2 = G.degree x % 2 := by
  rw [D.degree_eq_sum x, ends, endList, List.count_flatMap]
  exact sum_mod_two _ _ _ fun P _ ↦ count_ends_mod_two P x

end PathDecomposition

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every edge is a one-edge path. -/
theorem exists_single (e : Sym2 V) (he : e ∈ G.edgeSet) : ∃ P : GPath G, P.walk.edges = [e] := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    exact ⟨⟨a, b, Walk.cons hab Walk.nil, by simp [Walk.cons_isPath_iff, hab.ne]⟩, rfl⟩

/-- Every graph has a path decomposition: each edge on its own. -/
theorem nonempty_decomposition : Nonempty (PathDecomposition G) := by
  choose f hf using fun e : G.edgeSet ↦ exists_single e.1 e.2
  refine ⟨⟨(univ : Finset G.edgeSet).toList.map f, ?_, ?_⟩⟩
  · have : ((univ : Finset G.edgeSet).toList.map f).flatMap (fun P ↦ P.walk.edges) =
        (univ : Finset G.edgeSet).toList.map Subtype.val := by
      simp [List.flatMap_map, hf]
    rw [this]
    exact (nodup_toList _).map Subtype.val_injective
  · intro e he
    exact ⟨f ⟨e, he⟩, List.mem_map.mpr ⟨⟨e, he⟩, by simp, rfl⟩, by simp [hf]⟩

variable (G) in
/-- The path number: the fewest paths in a path decomposition of `G`. -/
noncomputable def pathNumber : ℕ := sInf {k | ∃ D : PathDecomposition G, D.paths.length = k}

theorem pathNumber_spec : ∃ D : PathDecomposition G, D.paths.length = pathNumber G := by
  obtain ⟨D⟩ := nonempty_decomposition (G := G)
  have h : D.paths.length ∈ {k | ∃ D' : PathDecomposition G, D'.paths.length = k} := ⟨D, rfl⟩
  exact Nat.sInf_mem ⟨_, h⟩

theorem pathNumber_le (D : PathDecomposition G) : pathNumber G ≤ D.paths.length :=
  Nat.sInf_le ⟨D, rfl⟩

/-- **Lower bound** `p(G) ≥ odd(G) / 2`, for every finite simple graph. -/
theorem card_odd_div_two_le_pathNumber : oddCount G / 2 ≤ pathNumber G := by
  obtain ⟨D, hD⟩ := pathNumber_spec (G := G)
  have := D.card_odd_le
  omega

end Gallai
