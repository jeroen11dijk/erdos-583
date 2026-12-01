import Gallai.Cycles
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Forests split into `odd / 2` paths

* `exists_maximal_path`: from any vertex there is a path that can't be extended at its end.
* `IsAcyclic.degree_eq_one_of_maximal`: in a forest, the far end of such a path is a leaf.
* `forest_decomposition`: **every forest has a path decomposition with exactly `odd / 2`
  paths.** Induction: take a path between two leaves, delete its edges, recurse.
* `pathNumber_forest`: so `p(F) = odd(F) / 2` for every forest (with the general lower bound).
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path from `x` whose end has all its neighbours on the path. -/
theorem exists_maximal_path (G : SimpleGraph V) (x : V) :
    ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ ∀ z, G.Adj y z → z ∈ p.support := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ p.length = k
  have hP0 : P 0 := ⟨x, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hspec := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) hP0
  obtain ⟨y, p, hp, hlen⟩ := hspec
  refine ⟨y, p, hp, fun z hyz ↦ ?_⟩
  by_contra hz
  have hq : (p.concat hyz).IsPath := hp.concat hz hyz
  have hle : (p.concat hyz).length ≤ Fintype.card V := (hq.length_lt).le
  have := Nat.le_findGreatest (P := P) hle ⟨z, p.concat hyz, hq, rfl⟩
  rw [Walk.length_concat, hlen] at this
  omega

/-- In a forest, the end of a maximal non-trivial path is a leaf. -/
theorem _root_.SimpleGraph.IsAcyclic.degree_eq_one_of_maximal {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {x y : V} {p : G.Walk x y} (hp : p.IsPath)
    (hmax : ∀ z, G.Adj y z → z ∈ p.support) (hnil : ¬ p.Nil) : G.degree y = 1 := by
  have hr : ¬ p.reverse.Nil := by simpa using hnil
  have hsub : G.neighborFinset y ⊆ {p.reverse.snd} := by
    intro z hz
    rw [mem_neighborFinset] at hz
    rw [mem_singleton]
    exact hG.eq_snd_of_adj_start hp.reverse hz (by simpa using hmax z hz)
  have hmem : p.reverse.snd ∈ G.neighborFinset y := by
    rw [mem_neighborFinset]; exact Walk.adj_snd hr
  rw [← card_neighborFinset_eq_degree, eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun z hz ↦ mem_singleton.mp (hsub hz)⟩, card_singleton]

/-- Deleting the edges of a path lowers each degree by the number of path edges there. -/
theorem degree_add_of_edgeSet {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {a b : V} {q : G.Walk a b} (hq : q.IsTrail)
    (hG' : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ q.edges) (v : V) :
    G'.degree v + q.edges.countP (fun e ↦ v ∈ e) = G.degree v := by
  have hmem : ∀ e, e ∈ G'.incidenceFinset v ↔ (e ∈ G.edgeSet ∧ e ∉ q.edges) ∧ v ∈ e := by
    intro e
    rw [mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq, hG']
  have hsplit : G.incidenceFinset v = G'.incidenceFinset v ∪ (q.edges.filter (v ∈ ·)).toFinset := by
    ext e
    rw [mem_union, hmem, mem_incidenceFinset, List.mem_toFinset, List.mem_filter]
    simp only [incidenceSet, Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨he, hv⟩
      by_cases hq' : e ∈ q.edges
      · exact Or.inr ⟨hq', hv⟩
      · exact Or.inl ⟨⟨he, hq'⟩, hv⟩
    · rintro (⟨⟨he, -⟩, hv⟩ | ⟨hq', hv⟩)
      · exact ⟨he, hv⟩
      · exact ⟨q.edges_subset_edgeSet hq', hv⟩
  have hdisj : Disjoint (G'.incidenceFinset v) (q.edges.filter (v ∈ ·)).toFinset := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [hmem] at he
    simp only [List.mem_toFinset, List.mem_filter] at he'
    exact he.1.2 he'.1
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hsplit,
    card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (hq.edges_nodup.filter _),
    List.countP_eq_length_filter]

/-- **Forests split into `odd / 2` paths.** -/
theorem forest_decomposition (n : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsAcyclic → #G.edgeFinset = n → ∃ D : PathDecomposition G, 2 * D.paths.length = oddCount G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hG hn
  classical
  by_cases hE : G.edgeFinset = ∅
  · -- no edges: the empty decomposition
    have hdeg : ∀ v, G.degree v = 0 := by
      intro v
      rw [← card_incidenceFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_incidenceFinset] at he
      have : e ∈ G.edgeFinset := mem_edgeFinset.mpr he.1
      simp [hE] at this
    refine ⟨⟨[], by simp, fun e he ↦ ?_⟩, ?_⟩
    · have : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      simp [hE] at this
    · simp [oddCount, hdeg]
  -- an edge `a b`, a leaf `y` at the end of a maximal path from `a`
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hE
  induction e₀ using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he₀
  obtain ⟨y, p, hp, hpmax⟩ := exists_maximal_path G a
  have hpnil : ¬ p.Nil := by
    intro hnil
    have hya : y = a := hnil.eq.symm
    subst hya
    have := hpmax b hab
    rw [Walk.Nil.eq_nil hnil] at this
    simp only [Walk.support_nil, List.mem_singleton] at this
    exact hab.ne this.symm
  have hy : G.degree y = 1 := hG.degree_eq_one_of_maximal hp hpmax hpnil
  -- a second leaf `z` at the end of a maximal path `q` from `y`
  obtain ⟨z, q, hq, hqmax⟩ := exists_maximal_path G y
  have hqnil : ¬ q.Nil := by
    intro hnil
    have hzy : z = y := hnil.eq.symm
    subst hzy
    have hr : ¬ p.reverse.Nil := by simpa using hpnil
    have := hqmax _ (Walk.adj_snd hr)
    rw [Walk.Nil.eq_nil hnil] at this
    simp only [Walk.support_nil, List.mem_singleton] at this
    exact (Walk.adj_snd hr).ne this.symm
  have hz : G.degree z = 1 := hG.degree_eq_one_of_maximal hq hqmax hqnil
  have hyz : y ≠ z := by
    intro h
    subst h
    rw [Walk.isPath_iff_eq_nil] at hq
    subst hq
    exact hqnil Walk.Nil.nil
  -- delete the edges of `q` and recurse
  obtain ⟨G', hG'def⟩ : ∃ G' : SimpleGraph V, G' = G.deleteEdges {e | e ∈ q.edges} := ⟨_, rfl⟩
  have hG'le : G' ≤ G := hG'def ▸ G.deleteEdges_le _
  have hG' : G'.IsAcyclic := hG.anti hG'le
  have hmemG' : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ q.edges := by
    intro e; rw [hG'def, edgeSet_deleteEdges]; rfl
  have hdeg := degree_add_of_edgeSet (G' := G') hq.isTrail hmemG'
  have hlt : #G'.edgeFinset < n := by
    rw [← hn]
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (edgeFinset_mono hG'le)]
    have hfirst : s(y, q.snd) ∈ q.edges := by
      cases q with
      | nil => exact absurd Walk.Nil.nil hqnil
      | cons h q' => simp
    refine ⟨s(y, q.snd), mem_edgeFinset.mpr (q.edges_subset_edgeSet hfirst), fun h ↦ ?_⟩
    exact ((hmemG' _).mp (mem_edgeFinset.mp h)).2 hfirst
  obtain ⟨D', hD'⟩ := ih _ hlt G' hG' rfl
  -- the odd vertices of `G'` are those of `G` minus the two leaves
  have hset : ({v | Odd (G'.degree v)} : Finset V) = ({v | Odd (G.degree v)} : Finset V) \ {y, z} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, Nat.odd_iff]
    have h1 := hdeg v
    have h2 := hq.isTrail.even_countP_edges_iff v
    rw [Nat.even_iff] at h2
    by_cases hvy : v = y
    · subst hvy
      have : (q.edges.countP fun e ↦ v ∈ e) % 2 ≠ 0 := fun h ↦ (h2.mp h hyz).1 rfl
      simp only [true_or, not_true_eq_false, and_false, iff_false]
      omega
    · by_cases hvz : v = z
      · subst hvz
        have : (q.edges.countP fun e ↦ v ∈ e) % 2 ≠ 0 := fun h ↦ (h2.mp h hyz).2 rfl
        simp only [or_true, not_true_eq_false, and_false, iff_false]
        omega
      · have : (q.edges.countP fun e ↦ v ∈ e) % 2 = 0 := h2.mpr fun _ ↦ ⟨hvy, hvz⟩
        simp only [hvy, hvz, or_self, not_false_eq_true, and_true]
        omega
  have hodd : oddCount G' + 2 = oddCount G := by
    have hsub : ({y, z} : Finset V) ⊆ ({v | Odd (G.degree v)} : Finset V) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_filter, mem_univ, true_and]
      rcases hv with rfl | rfl
      · rw [hy]; exact odd_one
      · rw [hz]; exact odd_one
    have := card_sdiff_of_subset hsub
    rw [card_pair hyz] at this
    have hle := card_le_card hsub
    rw [card_pair hyz] at hle
    unfold oddCount
    rw [hset, this]
    omega
  -- assemble: `q` plus the paths of `D'`, read in `G`
  let lift : GPath G' → GPath G := fun P ↦
    ⟨P.s, P.t, P.walk.mapLe hG'le, P.isPath.mapLe hG'le⟩
  have hlift : ∀ P, (lift P).walk.edges = P.walk.edges := fun P ↦ Walk.edges_mapLe_eq_edges _ _
  have hflat : ((⟨y, z, q, hq⟩ : GPath G) :: D'.paths.map lift).flatMap (fun P ↦ P.walk.edges) =
      q.edges ++ D'.edgeList := by
    simp only [List.flatMap_cons, List.flatMap_map, hlift, PathDecomposition.edgeList]
  refine ⟨⟨(⟨y, z, q, hq⟩ : GPath G) :: D'.paths.map lift, ?_, ?_⟩, ?_⟩
  · rw [hflat, List.nodup_append]
    refine ⟨hq.isTrail.edges_nodup, D'.nodup, fun e he e' he' hee' ↦ ?_⟩
    subst hee'
    exact ((hmemG' e).mp ((D'.mem_edgeList_iff e).mp he')).2 he
  · intro e he
    by_cases heq : e ∈ q.edges
    · exact ⟨⟨y, z, q, hq⟩, List.mem_cons_self .., heq⟩
    · obtain ⟨P, hP, heP⟩ := D'.covers e ((hmemG' e).mpr ⟨he, heq⟩)
      exact ⟨lift P, List.mem_cons_of_mem _ (List.mem_map_of_mem hP), by rw [hlift]; exact heP⟩
  · simp only [List.length_cons, List.length_map]
    omega

/-- **Forests:** `p(F) = odd(F) / 2` (the `h = 0` case of the cactus theorem, for any forest). -/
theorem pathNumber_forest (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    pathNumber G = oddCount G / 2 := by
  obtain ⟨D, hD⟩ := forest_decomposition _ G hG rfl
  have h1 := pathNumber_le D
  have h2 := card_odd_div_two_le_pathNumber (G := G)
  omega

end Gallai
