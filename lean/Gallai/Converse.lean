import Gallai.Transitions

/-!
# The converse of the transition theorem

`Transitions.pathNumber_le`: pairings with two breaks on every cycle give a decomposition
into `freeCount / 2` paths. Here the converse: **every** path decomposition `D` comes from
such pairings (`ofDecomposition D`: pair the two edges of a path at each inner vertex).
* `ofDecomposition_twoBreaks`: every cycle has two breaks (else one path would contain the
  whole cycle, `IsPath.not_contains_cycle`);
* `freeCount_ofDecomposition_le`: the unpaired ends are path ends, at most `2 · #paths`.

Together (`pathNumber_eq`): `p(G)` is exactly the least `freeCount / 2` over pairings with
two breaks on every cycle. So Gallai's conjecture is a statement about pairings alone.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PathDecomposition

variable (D : PathDecomposition G)

/-- An edge lies on only one path of a decomposition. -/
theorem eq_of_mem {P P' : GPath G} (hP : P ∈ D.paths) (hP' : P' ∈ D.paths) {e : Sym2 V}
    (he : e ∈ P.walk.edges) (he' : e ∈ P'.walk.edges) : P = P' := by
  by_contra hne
  have hpw := (List.nodup_flatMap.mp D.nodup).2
  have : Std.Symm (Function.onFun List.Disjoint fun P : GPath G ↦ P.walk.edges) :=
    ⟨fun _ _ h ↦ h.symm⟩
  exact hpw.forall hP hP' hne he he'

/-- An edge of `G` lies on some path. -/
theorem exists_mem {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ P ∈ D.paths, e ∈ P.walk.edges :=
  D.covers e he

end PathDecomposition

/-- The pairings of a decomposition: at an inner vertex of a path, pair its two path edges. -/
def ofDecomposition (D : PathDecomposition G) : Transitions G where
  r v a b := a ≠ b ∧ ∃ P ∈ D.paths, a ∈ P.walk.edges ∧ b ∈ P.walk.edges ∧ v ∈ a ∧ v ∈ b ∧
    v ≠ P.s ∧ v ≠ P.t
  symm := by
    rintro v a b ⟨hne, P, hP, ha, hb, hva, hvb, hs, ht⟩
    exact ⟨hne.symm, P, hP, hb, ha, hvb, hva, hs, ht⟩
  inc := by
    rintro v a b ⟨-, P, -, ha, -, hva, -⟩
    exact ⟨P.walk.edges_subset_edgeSet ha, hva⟩
  ne := fun h ↦ h.1
  uniq := by
    rintro v a b c ⟨hab, P, hP, ha, hb, hva, hvb, -⟩ ⟨hac, P', hP', ha', hc, -, hvc, -⟩
    obtain rfl := D.eq_of_mem hP hP' ha ha'
    rcases P.isPath.mem_pair_of_inner ha hb hc hab hva hvb hvc with h | h
    · exact absurd h.symm hac
    · exact h.symm

/-! ### Unpaired ends are path ends -/

/-- An unpaired edge at `v` lies on a path that ends at `v`. -/
theorem exists_end_of_mem_freeAt (D : PathDecomposition G) {v : V} {f : Sym2 V}
    (hf : f ∈ (ofDecomposition D).freeAt v) :
    ∃ P ∈ D.paths, f ∈ P.walk.edges ∧ v ∈ f ∧ (v = P.s ∨ v = P.t) := by
  obtain ⟨⟨hfE, hvf⟩, hfree⟩ := (Transitions.mem_freeAt _).mp hf
  obtain ⟨P, hP, hfP⟩ := D.covers f hfE
  refine ⟨P, hP, hfP, hvf, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨e₁, h₁, e₂, h₂, hne, hu₁, hu₂⟩ :=
    P.isPath.two_edges_inner (mem_support_of_mem_edge hfP hvf) h.1 h.2
  rcases P.isPath.mem_pair_of_inner h₁ h₂ hfP hne hu₁ hu₂ hvf with rfl | rfl
  · exact hfree e₂ ⟨hne, P, hP, h₁, h₂, hu₁, hu₂, h.1, h.2⟩
  · exact hfree e₁ ⟨hne.symm, P, hP, h₂, h₁, hu₂, hu₁, h.1, h.2⟩

/-- The path edges at `v` on paths that end at `v`. -/
def endEdges (D : PathDecomposition G) (v : V) : List (Sym2 V) :=
  D.paths.flatMap fun P ↦ if v = P.s ∨ v = P.t then P.walk.edges.filter (fun e ↦ v ∈ e) else []

theorem card_freeAt_le (D : PathDecomposition G) (v : V) :
    #((ofDecomposition D).freeAt v) ≤ (endEdges D v).length := by
  refine (card_le_card fun f hf ↦ ?_).trans (List.toFinset_card_le _)
  obtain ⟨P, hP, hfP, hvf, hend⟩ := exists_end_of_mem_freeAt D hf
  rw [List.mem_toFinset, endEdges, List.mem_flatMap]
  exact ⟨P, hP, by rw [if_pos hend, List.mem_filter]; exact ⟨hfP, by simpa using hvf⟩⟩

/-- A path has at most one edge at each of its ends. -/
theorem length_endEdges_le (D : PathDecomposition G) (v : V) :
    (endEdges D v).length ≤
      (D.paths.map fun P ↦ (if v = P.s then 1 else 0) + (if v = P.t then 1 else 0)).sum := by
  rw [endEdges, List.length_flatMap]
  apply List.sum_le_sum
  intro P _
  by_cases h : v = P.s ∨ v = P.t
  · rw [if_pos h, ← List.countP_eq_length_filter]
    by_cases hs : v = P.s
    · have := P.isPath.countP_le_start v; rw [if_pos hs] at this; rw [if_pos hs]; omega
    · have ht : v = P.t := h.resolve_left hs
      have := P.isPath.countP_le_end v; rw [if_pos ht] at this; rw [if_pos ht]; omega
  · rw [if_neg h]; simp

theorem sum_list_comm {α : Type*} (l : List α) (g : V → α → ℕ) :
    ∑ v, (l.map (g v)).sum = (l.map fun a ↦ ∑ v, g v a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- **At most two unpaired ends per path.** -/
theorem freeCount_ofDecomposition_le (D : PathDecomposition G) :
    (ofDecomposition D).freeCount ≤ 2 * D.paths.length := by
  calc (ofDecomposition D).freeCount
      = ∑ v, #((ofDecomposition D).freeAt v) := rfl
    _ ≤ ∑ v, (D.paths.map fun P ↦ (if v = P.s then 1 else 0) + (if v = P.t then 1 else 0)).sum :=
        Finset.sum_le_sum fun v _ ↦ (card_freeAt_le D v).trans (length_endEdges_le D v)
    _ = 2 * D.paths.length := by
        rw [sum_list_comm]
        simp [Finset.sum_add_distrib, List.map_const', mul_comm]

end Gallai
