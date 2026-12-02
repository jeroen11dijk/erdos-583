import Gallai.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Paths and cycles: counting edges at a vertex

General facts used by the cactus lower bound.

* `card_le_countP`: in a duplicate-free list, `countP` is at least the size of any finset of
  members satisfying the predicate.
* `IsPath.countP_le_start` / `IsPath.countP_le_end`: a path has at most 2 edges at any
  vertex, and at most 1 at each end.
* `IsCycle.exists_two_edges`: every vertex of a cycle lies on two different cycle edges.
* `IsPath.not_contains_cycle`: **no path contains all edges of a cycle.**
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem card_le_countP {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (P : α → Bool)
    (F : Finset α) (hF : ∀ e ∈ F, e ∈ l ∧ P e) : F.card ≤ l.countP P := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  exact card_le_card fun e he ↦ by simpa using hF e he

/-- A path has at most 2 edges at any vertex, and at most 1 at its start. -/
theorem _root_.SimpleGraph.Walk.IsPath.countP_le_start {a b : V} {p : G.Walk a b} (hp : p.IsPath) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) ≤ if x = a then 1 else 2 := by
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    have ih := ih hp.1
    rw [Walk.edges_cons, List.countP_cons]
    by_cases hxu : x = u
    · subst hxu
      have h0 : q.edges.countP (fun e ↦ x ∈ e) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hxe
        exact hp.2 (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, he, by simpa using hxe⟩))
      simp [h0]
    · have hxv : x ∈ s(u, v) ↔ x = v := by simp [hxu]
      by_cases hv : x = v <;> simp_all

theorem _root_.SimpleGraph.Walk.IsPath.countP_le_end {a b : V} {p : G.Walk a b} (hp : p.IsPath) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) ≤ if x = b then 1 else 2 := by
  have := hp.reverse.countP_le_start x
  rwa [Walk.edges_reverse, List.countP_reverse] at this

theorem _root_.SimpleGraph.Walk.IsPath.countP_le_two {a b : V} {p : G.Walk a b} (hp : p.IsPath) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) ≤ 2 := by
  have := hp.countP_le_start x
  split_ifs at this <;> omega

/-- Every vertex of a cycle lies on two different edges of the cycle. -/
theorem _root_.SimpleGraph.Walk.IsCycle.exists_two_edges {u y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hy : y ∈ c.support) :
    ∃ e₁ e₂, e₁ ∈ c.edges ∧ e₂ ∈ c.edges ∧ e₁ ≠ e₂ ∧ y ∈ e₁ ∧ y ∈ e₂ := by
  obtain ⟨w₁, w₂, hne, hset⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hy)
  have h₁ : w₁ ∈ c.toSubgraph.neighborSet y := by rw [hset]; simp
  have h₂ : w₂ ∈ c.toSubgraph.neighborSet y := by rw [hset]; simp
  refine ⟨s(y, w₁), s(y, w₂), Walk.adj_toSubgraph_iff_mem_edges.mp h₁,
    Walk.adj_toSubgraph_iff_mem_edges.mp h₂, ?_, by simp, by simp⟩
  exact fun h ↦ hne (Sym2.congr_right.mp h)

theorem mem_support_of_mem_edge {u v x : V} {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges)
    (hx : x ∈ e) : x ∈ p.support :=
  Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, he, hx⟩)

/-- A cycle meets any vertex in at most two edges. -/
theorem _root_.SimpleGraph.Walk.IsCycle.countP_le_two {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (v : V) : c.edges.countP (fun e ↦ v ∈ e) ≤ 2 := by
  by_cases hv : v ∈ c.support
  · have hperm := (c.rotate_edges v hv).perm
    rw [← hperm.countP_eq]
    have hc' : (c.rotate v hv).IsCycle := (Walk.isCycle_rotate hv).mpr hc
    generalize c.rotate v hv = c' at hc'
    cases c' with
    | nil => exact absurd hc' Walk.IsCycle.not_of_nil
    | cons h p =>
      have hp := ((Walk.cons_isCycle_iff p h).mp hc').1
      have := hp.countP_le_end v
      rw [if_pos rfl] at this
      rw [Walk.edges_cons, List.countP_cons]
      split_ifs <;> omega
  · have : c.edges.countP (fun e ↦ v ∈ e) = 0 := by
      rw [List.countP_eq_zero]
      intro e he hve
      exact hv (mem_support_of_mem_edge he (by simpa using hve))
    omega

/-- On a path, a vertex of a cycle contained in the path meets at least two path edges. -/
theorem two_le_countP_of_cycle_subset {a b u y : V} {p : G.Walk a b} (hp : p.IsPath)
    {c : G.Walk u u} (hc : c.IsCycle) (hsub : ∀ e ∈ c.edges, e ∈ p.edges) (hy : y ∈ c.support) :
    2 ≤ p.edges.countP (fun e ↦ y ∈ e) := by
  obtain ⟨e₁, e₂, h₁, h₂, hne, hy₁, hy₂⟩ := hc.exists_two_edges hy
  have := card_le_countP hp.isTrail.edges_nodup (fun e ↦ y ∈ e) {e₁, e₂} (by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp_all)
  rwa [card_pair hne] at this

/-- **No path contains all edges of a cycle.** Every cycle vertex would meet two path edges, so
the path starts outside the cycle; where it first enters the cycle, that vertex meets a third
path edge. -/
theorem _root_.SimpleGraph.Walk.IsPath.not_contains_cycle {a b u : V} {p : G.Walk a b} (hp : p.IsPath)
    {c : G.Walk u u} (hc : c.IsCycle) (hsub : ∀ e ∈ c.edges, e ∈ p.edges) : False := by
  -- the start of `p` is not on the cycle
  have ha : a ∉ c.support := by
    intro ha
    have h2 := two_le_countP_of_cycle_subset hp hc hsub ha
    have h1 := hp.countP_le_start a
    simp at h1
    omega
  -- `u` is on `p`
  obtain ⟨e₀, -, he₀, -, -, hu₀, -⟩ := hc.exists_two_edges (Walk.start_mem_support c)
  have hu : u ∈ p.support := mem_support_of_mem_edge (hsub _ he₀) hu₀
  -- the first dart of `p` entering the cycle
  obtain ⟨d, hd, hd₁, hd₂⟩ := (p.takeUntil u hu).exists_boundary_dart {x | x ∉ c.support} ha
    (by simp [Walk.start_mem_support])
  simp only [Set.mem_ofPred_eq, not_not] at hd₁ hd₂
  have hdp : d.edge ∈ p.edges :=
    Walk.edge_mem_edges_of_mem_darts (p.darts_takeUntil_subset_darts hu hd)
  obtain ⟨e₁, e₂, h₁, h₂, hne, hy₁, hy₂⟩ := hc.exists_two_edges hd₂
  have hd_ne : ∀ e ∈ c.edges, d.edge ≠ e := by
    rintro e he rfl
    exact hd₁ (mem_support_of_mem_edge he (Sym2.mem_mk_left d.fst d.snd))
  have h3 := card_le_countP hp.isTrail.edges_nodup (fun e ↦ d.snd ∈ e) {d.edge, e₁, e₂} (by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hdp, decide_eq_true (Sym2.mem_mk_right d.fst d.snd)⟩
    · exact ⟨hsub _ h₁, by simpa using hy₁⟩
    · exact ⟨hsub _ h₂, by simpa using hy₂⟩)
  rw [card_insert_of_notMem (by simp [hd_ne _ h₁, hd_ne _ h₂]), card_pair hne] at h3
  have := hp.countP_le_two d.snd
  omega

end Gallai
