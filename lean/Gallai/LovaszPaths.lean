import Gallai.Lovasz

/-!
# Lovász 1968, Theorem 2: `u/2 + g − 1` paths

Paper: vault `Proofs/Lovász paths and cycles.md` (L. Lovász, "On covering of graphs", Theorem 2).

`lovasz_paths`: a graph with `u` odd and `g ≥ 1` even vertices splits into at most
`u/2 + g − 1` paths.
`pathNumber_le_card_sub_one`: so every graph on `n` vertices splits into at most `n − 1` paths.

Lovász hangs a pendant vertex on all but one even vertex and applies Theorem 1. We do the same
one pendant at a time (`lovasz_paths_aux`, induction on `g`):
* **`g = 1`**: Theorem 1 gives `⌊n/2⌋ = u/2` pieces, and the `u` odd vertices already need `u/2`
  paths, so there is no cycle;
* **step**: hang `none — some z` on an even vertex `z` (`pend G z`). Then `z` and `none` are odd,
  so `g` drops by one and `u` grows by two. Recurse, drop the pendant edge, go back to `V`.
  Dropping a pendant edge keeps paths paths.
-/

set_option linter.unusedSectionVars false

universe u

namespace Gallai

open SimpleGraph Finset

/-! ### All-path list decompositions -/

section Open

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (L : LDecomp G)

theorem LDecomp.cycles_toPC_eq_nil (h : ∀ q ∈ L.pieces, q.2 = false) : L.toPC.cycles = [] := by
  show L.sums.filterMap Sum.getRight? = []
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hs
  obtain ⟨l, b⟩ := p
  obtain rfl : b = false := h _ hp
  rfl

theorem LDecomp.allOpen_of_cycles_nil (h : L.toPC.cycles = []) : ∀ q ∈ L.pieces, q.2 = false := by
  intro q hq
  obtain ⟨l, b⟩ := q
  cases b
  · rfl
  · exfalso
    have hs : toSum (l, true) (L.valid _ hq) ∈ L.sums :=
      List.mem_map.mpr ⟨⟨_, hq⟩, List.mem_attach _ _, rfl⟩
    have h' : L.sums.filterMap Sum.getRight? = [] := h
    have := List.filterMap_eq_nil_iff.mp h' _ hs
    simp [toSum] at this

/-- A list decomposition into paths only bounds `pathNumber`. -/
theorem LDecomp.pathNumber_le_of_allOpen (h : ∀ q ∈ L.pieces, q.2 = false) :
    pathNumber G ≤ L.pieces.length := by
  have hc := L.cycles_toPC_eq_nil h
  have hs := L.size_toPC
  simp only [PCDecomposition.size, hc, List.length_nil, add_zero] at hs
  let P : PathDecomposition G := ⟨L.toPC.paths, by simpa [hc] using L.toPC.nodup,
    fun e he ↦ (L.toPC.covers e he).resolve_right (by simp [hc])⟩
  exact (pathNumber_le P).trans (by show L.toPC.paths.length ≤ _; omega)

end Open

/-- Even vertices plus odd vertices: all vertices. -/
theorem evens_add_oddCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #({v | Even (G.degree v)} : Finset V) + oddCount G = Fintype.card V := by
  rw [oddCount, ← card_univ, ← card_filter_add_card_filter_not
    (s := univ) (p := fun v ↦ Even (G.degree v))]
  congr 2
  ext v; simp [Nat.not_even_iff_odd]

/-- A pendant on an even vertex makes it odd, and the new vertex is odd too. -/
theorem pend_card_evens {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (z : V)
    [DecidableRel G.Adj] [DecidableRel (pend G z).Adj] (hz : Even (G.degree z)) :
    #({u | Even ((pend G z).degree u)} : Finset (Option V)) + 1 =
      #({v | Even (G.degree v)} : Finset V) := by
  have h : ({u | Even ((pend G z).degree u)} : Finset (Option V)) =
      (({v | Even (G.degree v)} : Finset V).erase z).map Function.Embedding.some := by
    ext u
    rcases u with _ | v
    · simp [pend_degree_none]
    · simp only [mem_filter, mem_univ, true_and, mem_map, mem_erase,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, pend_degree_some]
      split_ifs with hvz
      · subst hvz
        simp [Nat.even_add_one, hz]
      · simp [hvz]
  rw [h, card_map, card_erase_add_one (by simpa using hz)]

/-- **Lovász's Theorem 2, induction form.** With `k + 1` even vertices, at most
`u/2 + k` pieces, all of them paths. -/
theorem lovasz_paths_aux : ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], #({v | Even (G.degree v)} : Finset V) = k + 1 →
      ∃ L : LDecomp G, (∀ q ∈ L.pieces, q.2 = false) ∧ L.pieces.length ≤ oddCount G / 2 + k := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G _ hg
    obtain ⟨L, hL⟩ := lovasz_aux _ G le_rfl
    have hsplit := evens_add_oddCount G
    obtain ⟨m, hm⟩ := G.even_card_odd_degree_vertices
    have hm' : oddCount G = m + m := hm
    have hσ := sigma_le_card (G := G)
    have hodd := L.toPC.card_odd_le
    have hsize := L.size_toPC
    simp only [PCDecomposition.size] at hsize
    have hc : L.toPC.cycles = [] := by
      rw [← List.length_eq_zero_iff]
      omega
    exact ⟨L, L.allOpen_of_cycles_nil hc, by omega⟩
  | succ k ih =>
    intro V _ _ G _ hg
    classical
    obtain ⟨z, hz⟩ : ∃ z, Even (G.degree z) := by
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #({v | Even (G.degree v)} : Finset V))
      exact ⟨z, by simpa using hz⟩
    have hge := pend_card_evens G z hz
    have hsplit := evens_add_oddCount G
    have hsplit' := evens_add_oddCount (pend G z)
    rw [Fintype.card_option] at hsplit'
    obtain ⟨L', hopen', hL'⟩ := ih (pend G z) (by omega)
    obtain ⟨L₂, hL₂, ho₂⟩ := L'.dropPendant (w := none) (z := some z) pend_adj_none
    obtain ⟨L₃, hL₃, ho₃⟩ : ∃ L₃ : LDecomp (G.map (Function.Embedding.some : V ↪ Option V)),
        L₃.pieces.length ≤ L'.pieces.length ∧
          ∀ q' ∈ L₃.pieces, ∃ q ∈ L'.pieces, q'.2 = q.2 := by
      rw [← pend_deleteEdges]; exact ⟨L₂, hL₂, ho₂⟩
    obtain ⟨L, hL, ho⟩ := L₃.ofMapSome
    refine ⟨L, fun q hq ↦ ?_, by omega⟩
    obtain ⟨q₃, hq₃, h₃⟩ := ho q hq
    obtain ⟨q', hq', h'⟩ := ho₃ q₃ hq₃
    rw [h₃, h', hopen' q' hq']

/-- **Lovász (1968), Theorem 2.** A graph with `u` odd and `g ≥ 1` even vertices splits into at
most `u/2 + g − 1` paths. -/
theorem lovasz_paths {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : 1 ≤ #({v | Even (G.degree v)} : Finset V)) :
    pathNumber G ≤ oddCount G / 2 + #({v | Even (G.degree v)} : Finset V) - 1 := by
  obtain ⟨L, ho, hL⟩ := lovasz_paths_aux (#({v | Even (G.degree v)} : Finset V) - 1) G (by omega)
  exact (L.pathNumber_le_of_allOpen ho).trans (by omega)

/-- **Every graph on `n` vertices splits into at most `n − 1` paths** (Lovász 1968). -/
theorem pathNumber_le_card_sub_one {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pathNumber G ≤ Fintype.card V - 1 := by
  have hsplit := evens_add_oddCount G
  obtain ⟨m, hm⟩ := G.even_card_odd_degree_vertices
  have hm' : oddCount G = m + m := hm
  by_cases hg : 1 ≤ #({v | Even (G.degree v)} : Finset V)
  · have := lovasz_paths G hg
    omega
  · have := pathNumber_le_of_one_even G (by omega)
    omega

end Gallai
