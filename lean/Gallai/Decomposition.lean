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
