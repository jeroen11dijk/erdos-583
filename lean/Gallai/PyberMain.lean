import Gallai.Pyber
import Gallai.LovaszPaths

/-!
# Pyber 1996: Gallai holds when the even-degree vertices induce a forest

L. Pyber, "Covering the edges of a connected graph by paths", JCTB 66 (1996), Theorem 0.

`pyber`: if the subgraph induced by the even-degree vertices is acyclic, then `G` (connected or
not) splits into at most `⌊n/2⌋` paths.
`pyber_of_cycles`: the same, stated as in the paper: every cycle has a vertex of odd degree.

Proof (Pyber): take a Lovász decomposition with at most `⌊n/2⌋` pieces and, among those, the
fewest cycles. If a cycle `C` is left, every vertex of `C` has two even neighbours on `C`
(`LDecomp.pyber_chain`, after rotating `C` to start at that vertex). So the even vertices of `C`
induce a nonempty graph of minimum degree `≥ 2`, which has at least as many edges as vertices and
hence a cycle. That cycle lies among the even vertices: contradiction. So there are no cycles.
-/

set_option linter.unusedSectionVars false

universe u

namespace Gallai

open SimpleGraph Finset

/-- A nonempty vertex set in which every vertex has two different neighbours induces a graph
with a cycle. -/
theorem not_isAcyclic_of_two_nbrs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (hS : S.Nonempty)
    (h2 : ∀ v ∈ S, ∃ y z, y ≠ z ∧ y ∈ S ∧ z ∈ S ∧ G.Adj v y ∧ G.Adj v z) :
    ¬ (G.induce (S : Set V)).IsAcyclic := by
  classical
  intro hac
  haveI : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have h1 := hac.ncard_edgeSet_add_one_le_card
  set H := G.induce (S : Set V)
  have hdeg : ∀ v : (S : Set V), 2 ≤ H.degree v := by
    intro v
    obtain ⟨y, z, hyz, hy, hz, hvy, hvz⟩ := h2 v.1 v.2
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({⟨y, hy⟩, ⟨z, hz⟩} : Finset (S : Set V)) ⊆ H.neighborFinset v := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hvy
      · exact hvz
    calc 2 = #({⟨y, hy⟩, ⟨z, hz⟩} : Finset (S : Set V)) := by
          rw [card_pair]; intro h; exact hyz (congrArg Subtype.val h)
      _ ≤ _ := card_le_card hsub
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hge := Finset.card_nsmul_le_sum (univ : Finset (S : Set V)) (fun v ↦ H.degree v) 2
    (fun v _ ↦ hdeg v)
  rw [smul_eq_mul, card_univ] at hge
  rw [Nat.card_eq_fintype_card] at h1
  have hE : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- **Pyber (1996).** If the even-degree vertices of `G` induce a forest, then `G` splits into at
most `⌊n/2⌋` paths. -/
theorem pyber {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hF : (G.induce {v | Even (G.degree v)}).IsAcyclic) : pathNumber G ≤ Fintype.card V / 2 := by
  classical
  have hex : ∃ k, ∃ L : LDecomp G, L.pieces.length ≤ Fintype.card V / 2 ∧ L.ncyc = k := by
    obtain ⟨L, hL⟩ := lovasz_aux _ G le_rfl
    exact ⟨_, L, hL.trans (Nat.div_le_div_right sigma_le_card), rfl⟩
  obtain ⟨L, hLlen, hLc⟩ := Nat.find_spec hex
  have hmin : ∀ L' : LDecomp G, L'.pieces.length = L.pieces.length → L.ncyc ≤ L'.ncyc := by
    intro L' hl
    rw [hLc]
    exact Nat.find_min' hex ⟨L', hl ▸ hLlen, rfl⟩
  have hopen : ∀ q ∈ L.pieces, q.2 = false := by
    rintro ⟨c, b⟩ hq
    cases b
    · rfl
    exfalso
    -- every vertex of the cycle has two even neighbours on it
    have h2 : ∀ v ∈ c, ∃ y z, y ≠ z ∧ y ∈ c ∧ z ∈ c ∧ G.Adj v y ∧ G.Adj v z ∧
        Even (G.degree y) ∧ Even (G.degree z) := by
      intro v hv
      obtain ⟨L₁, m, hm, hl, hc, hsub⟩ := L.rotate hq hv
      have hmin₁ : ∀ L' : LDecomp G, L'.pieces.length = L₁.pieces.length →
          L₁.ncyc ≤ L'.ncyc := fun L' h ↦ hc ▸ hmin L' (h.trans hl)
      obtain ⟨y, z, hyz, hy, hz, hyv, hzv, hye, hze⟩ := L₁.pyber_chain hmin₁ hm
      exact ⟨y, z, hyz, hsub y hy, hsub z hz, hyv.symm, hzv.symm, hye, hze⟩
    let S : Finset V := c.toFinset.filter fun v ↦ Even (G.degree v)
    have hne : S.Nonempty := by
      obtain ⟨v, hv⟩ : ∃ v, v ∈ c := by
        cases c with
        | nil => have := (L.valid _ hq).2.2; simp at this
        | cons v _ => exact ⟨v, List.mem_cons_self⟩
      obtain ⟨y, -, -, hy, -, -, -, hye, -⟩ := h2 v hv
      exact ⟨y, by simp [S, hy, hye]⟩
    apply not_isAcyclic_of_two_nbrs S hne
    · intro v hv
      simp only [S, mem_filter, List.mem_toFinset] at hv
      obtain ⟨y, z, hyz, hy, hz, hvy, hvz, hye, hze⟩ := h2 v hv.1
      exact ⟨y, z, hyz, by simp [S, hy, hye], by simp [S, hz, hze], hvy, hvz⟩
    · have hSe : ∀ v : (S : Set V), v.1 ∈ {v | Even (G.degree v)} := by
        intro v
        have := v.2
        simp only [S, coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at this
        exact this.2
      let g : G.induce (S : Set V) →g G.induce {v | Even (G.degree v)} :=
        { toFun := fun v ↦ ⟨v.1, hSe v⟩, map_rel' := fun {_ _} h ↦ h }
      refine hF.comap g ?_
      intro a b h
      have hv := congrArg (fun w : {v | Even (G.degree v)} ↦ w.1) h
      exact Subtype.ext hv
  exact (L.pathNumber_le_of_allOpen hopen).trans hLlen

/-- **Pyber (1996), as stated in the paper:** if every cycle of `G` contains a vertex of odd
degree, then `G` splits into at most `⌊n/2⌋` paths. -/
theorem pyber_of_cycles {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ∃ w ∈ c.support, Odd (G.degree w)) :
    pathNumber G ≤ Fintype.card V / 2 := by
  apply pyber
  intro v c hc
  let f : G.induce {v | Even (G.degree v)} →g G := (Embedding.induce (G := G) _).toHom
  obtain ⟨w, hw, hodd⟩ := h _ (c.map f) (hc.map (Embedding.induce (G := G) _).injective)
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  exact Nat.not_even_iff_odd.mpr hodd u.2

end Gallai
