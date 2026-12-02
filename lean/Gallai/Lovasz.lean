import Gallai.LovaszPendant

/-!
# Lovász 1968: every graph is `⌊n/2⌋` paths and cycles

Paper: vault `Proofs/Lovász paths and cycles.md` (L. Lovász, "On covering of graphs", Theory of
Graphs, Tihany 1966, Academic Press 1968, Theorem 1).

`lovasz_sigma`: `pcNumber G ≤ σ(G) / 2`, with `σ` the number of non-isolated vertices.
`lovasz`: `pcNumber G ≤ n / 2`.
`pcNumber_eq_of_one_even`: with at most one even vertex, `pcNumber G = n / 2`.

The proof is induction on `λ = 2|E| − σ` (`lovasz_aux`):
* **base** `λ = 0`: `G` is a matching, one piece per edge;
* **case B** (an even non-isolated vertex `y`): pivot at a neighbour `x` of `y` (`pivG`), recurse,
  reroute;
* **case A** (all non-isolated vertices odd, so some vertex `x` has degree `≥ 3`): hang a pendant
  `none — some z` on a neighbour `z` of `x` (graph `pend G z` on `Option V`), pivot at `x`
  (which removes exactly `xz`), recurse, reroute, drop the pendant, go back to `V`. Lovász
  subdivides `xz` instead; the graph that the induction is applied to is the same.
-/

set_option linter.unusedSectionVars false

universe u

namespace Gallai

open SimpleGraph Finset

/-! ### Base case: one piece per edge -/

theorem exists_LDecomp_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ L : LDecomp G, L.pieces.length = #G.edgeFinset := by
  let rep : Sym2 V → V × V := fun e ↦ Quot.out e
  have hrep : ∀ e : Sym2 V, s((rep e).1, (rep e).2) = e := fun e ↦ Quot.out_eq e
  let piece : Sym2 V → List V × Bool := fun e ↦ ([(rep e).1, (rep e).2], false)
  have hpe : ∀ e, pieceEdges (piece e) = [e] := fun e ↦ by
    show [s((rep e).1, (rep e).2)] = [e]
    rw [hrep]
  refine ⟨⟨G.edgeFinset.toList.map piece, ?_, ?_, ?_⟩, by simp⟩
  · intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    rw [mem_toList, mem_edgeFinset, ← hrep e] at he
    exact ⟨by simp [he.ne], List.isChain_pair.mpr he, le_rfl⟩
  · rw [List.flatMap_map]
    simp only [hpe, List.flatMap_singleton']
    exact nodup_toList _
  · intro e he
    exact ⟨piece e, List.mem_map_of_mem (mem_toList.mpr (mem_edgeFinset.mpr he)), by
      rw [hpe]; simp⟩

/-! ### The pendant graph for case A -/

section Pendant

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (z : V)

/-- `G` on `Option V`, plus a pendant edge `none — some z`. -/
def pend : SimpleGraph (Option V) :=
  G.map (Function.Embedding.some : V ↪ Option V) ⊔ edge (some z) none

variable {G z}

theorem pend_adj_none (u : Option V) : (pend G z).Adj none u ↔ u = some z := by
  simp only [pend, sup_adj, edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · obtain ⟨a, b, -, ha, -⟩ := (map_adj _ G none u).mp h
      simp at ha
    · rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · exact h
  · rintro rfl
    exact Or.inr ⟨by simp, by simp⟩

theorem pend_adj_some (v w : V) : (pend G z).Adj (some v) (some w) ↔ G.Adj v w := by
  simp only [pend, sup_adj, edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact (map_adj_apply (f := Function.Embedding.some)).mp h
    · rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> simp at h
  · intro h
    exact Or.inl ((map_adj_apply (f := Function.Embedding.some)).mpr h)

theorem pend_adj_some_none (v : V) : (pend G z).Adj (some v) none ↔ v = z := by
  rw [(pend G z).adj_comm, pend_adj_none, Option.some.injEq]

theorem pend_deleteEdges :
    (pend G z).deleteEdges {s(none, some z)} = G.map (Function.Embedding.some : V ↪ Option V) := by
  ext a b
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hne⟩
    rcases a with _ | a <;> rcases b with _ | b
    · exact (h.ne rfl).elim
    · rw [pend_adj_none] at h
      obtain rfl := Option.some.inj h
      exact absurd rfl hne
    · rw [pend_adj_some_none] at h; subst h; exact absurd Sym2.eq_swap hne
    · exact (map_adj_apply (f := Function.Embedding.some)).mpr ((pend_adj_some a b).mp h)
  · intro h
    obtain ⟨a', b', hab, rfl, rfl⟩ := (map_adj _ G a b).mp h
    refine ⟨(pend_adj_some a' b').mpr hab, ?_⟩
    intro h'
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨-, h2⟩ <;> simp at *

variable [DecidableRel G.Adj] [DecidableRel (pend G z).Adj]

theorem pend_degree_some (v : V) :
    (pend G z).degree (some v) = G.degree v + if v = z then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have h : (pend G z).neighborFinset (some v) = (G.neighborFinset v).map
      (Function.Embedding.some : V ↪ Option V) ∪ (if v = z then {none} else ∅) := by
    ext u
    rcases u with _ | w
    · simp only [mem_neighborFinset, pend_adj_some_none, mem_union, mem_map,
        Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false, false_or]
      split_ifs <;> simp_all
    · simp only [mem_neighborFinset, pend_adj_some, mem_union, mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right]
      split_ifs <;> simp
  rw [h, card_union_of_disjoint, card_map]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro u hu hu'
    split_ifs at hu' with hv
    · rw [mem_singleton] at hu'
      subst hu'
      simp at hu
    · simp at hu'

theorem pend_degree_none : (pend G z).degree none = 1 := by
  rw [← card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨some z, ?_⟩
  ext u
  simp [mem_neighborFinset, pend_adj_none]

theorem pend_card_edges : #(pend G z).edgeFinset = #G.edgeFinset + 1 := by
  have h1 : #(pend G z).edgeFinset =
      #(G.map (Function.Embedding.some : V ↪ Option V)).edgeFinset + 1 :=
    @card_edgeFinset_sup_edge (Option V) (G.map (Function.Embedding.some : V ↪ Option V))
      (some z) none _ _ (pend G z).fintypeEdgeSet (by
        intro h
        obtain ⟨a, b, -, -, hb⟩ := (map_adj _ G _ _).mp h
        simp at hb) (by simp)
  rw [h1, card_edgeFinset_map]

theorem pend_sigma (hz : G.degree z ≠ 0) : sigma (pend G z) = sigma G + 1 := by
  unfold sigma
  have h : (({u | (pend G z).degree u ≠ 0} : Finset (Option V))) =
      insert none ((({v | G.degree v ≠ 0} : Finset V)).map Function.Embedding.some) := by
    ext u
    rcases u with _ | v
    · simp [pend_degree_none]
    · simp only [mem_filter, mem_univ, true_and, mem_insert, reduceCtorEq, false_or, mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, pend_degree_some]
      split_ifs with hvz
      · subst hvz
        constructor <;> intro <;> omega
      · simp
  rw [h, card_insert_of_notMem (by simp), card_map]

end Pendant

/-! ### The induction -/

/-- If no vertex has degree `≥ 2`, then `2|E| ≤ σ`. -/
theorem two_mul_card_edges_le_sigma {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ v, G.degree v < 2) : 2 * #G.edgeFinset ≤ sigma G := by
  rw [← sum_degrees_eq_twice_card_edges, sigma, card_filter]
  exact sum_le_sum fun v _ ↦ by have := h v; split_ifs <;> omega

/-- **Lovász's theorem, induction form.** -/
theorem lovasz_aux : ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 * #G.edgeFinset - sigma G ≤ n →
      ∃ L : LDecomp G, L.pieces.length ≤ sigma G / 2 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hlam
    obtain ⟨L, hL⟩ := exists_LDecomp_edges G
    exact ⟨L, by omega⟩
  | succ n ih =>
    intro V _ _ G _ hlam
    by_cases hle : 2 * #G.edgeFinset - sigma G ≤ n
    · exact ih G hle
    by_cases hB : ∃ y, Even (G.degree y) ∧ G.degree y ≠ 0
    · /- Case B: an even non-isolated vertex `y`; pivot at a neighbour `x`. -/
      obtain ⟨y, hye, hy0⟩ := hB
      obtain ⟨x, hx⟩ : ∃ x, G.Adj y x := by
        obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hy0)
        exact ⟨x, (mem_neighborFinset _ _ _).mp hx⟩
      have hyR : y ∈ pivR G x := mem_pivR.mpr ⟨hx, hye⟩
      have hR := card_pos.mpr ⟨y, hyR⟩
      have hE := card_edgeFinset_pivG (G := G) x
      have hσ₁ := sigma_le_sigma_pivG (G := G) x
      have hσ₂ := sigma_pivG_le (G := G) x
      obtain ⟨L', hL'⟩ := ih (pivG G x) (by omega)
      obtain ⟨L, hL⟩ := L'.reroute_piv x
      exact ⟨L, by rw [hL]; exact hL'.trans (Nat.div_le_div_right hσ₂)⟩
    · /- Case A: all non-isolated vertices odd. -/
      push Not at hB
      have hodd : ∀ v, G.degree v ≠ 0 → Odd (G.degree v) :=
        fun v hv ↦ Nat.not_even_iff_odd.mp fun he ↦ hv (hB v he)
      obtain ⟨x, hx2⟩ : ∃ x, 2 ≤ G.degree x := by
        by_contra h
        push Not at h
        have := two_mul_card_edges_le_sigma G h
        omega
      obtain ⟨z, hxz⟩ : ∃ z, G.Adj x z := by
        obtain ⟨z, hz⟩ := card_pos.mp
          (by rw [card_neighborFinset_eq_degree]; omega : 0 < #(G.neighborFinset x))
        exact ⟨z, (mem_neighborFinset _ _ _).mp hz⟩
      have hx3 : 3 ≤ G.degree x := by
        obtain ⟨k, hk⟩ := hodd x (by omega)
        omega
      classical
      -- the pendant graph and the pivot at `some x`
      have hR : pivR (pend G z) (some x) = {some z} := by
        ext a
        rw [mem_pivR, mem_singleton]
        rcases a with _ | w
        · simp only [reduceCtorEq, iff_false, not_and]
          intro h
          rw [pend_adj_none, Option.some.injEq] at h
          exact absurd h hxz.ne
        · rw [pend_adj_some, pend_degree_some, Option.some.injEq]
          constructor
          · rintro ⟨hw, hev⟩
            by_contra hwz
            rw [if_neg hwz, add_zero] at hev
            exact (Nat.not_even_iff_odd.mpr (hodd w (fun h0 ↦ by
              have := G.degree_pos_iff_exists_adj w |>.mpr ⟨x, hw⟩; omega))) hev
          · rintro rfl
            refine ⟨hxz.symm, ?_⟩
            rw [if_pos rfl]
            have hz0 : G.degree w ≠ 0 := by
              have := G.degree_pos_iff_exists_adj w |>.mpr ⟨x, hxz.symm⟩; omega
            exact (hodd w hz0).add_one
      have hE := card_edgeFinset_pivG (G := pend G z) (some x)
      rw [hR, card_singleton, pend_card_edges] at hE
      have hdx := degree_pivG_self (G := pend G z) (some x)
      rw [hR, card_singleton, pend_degree_some, if_neg hxz.ne] at hdx
      have hσ₁ := sigma_le_sigma_pivG_of_ne_zero (G := pend G z) (x := some x) (by omega)
      have hσ₂ := sigma_pivG_le (G := pend G z) (some x)
      have hz0 : G.degree z ≠ 0 := by
        have := G.degree_pos_iff_exists_adj z |>.mpr ⟨x, hxz.symm⟩; omega
      rw [pend_sigma hz0] at hσ₁ hσ₂
      -- `σ(G)` is even: all its vertices are odd
      have hσeven : Even (sigma G) := by
        have : sigma G = oddCount G := by
          unfold sigma oddCount
          congr 1
          ext v
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨hodd v, fun h h0 ↦ by rw [h0] at h; exact Nat.not_odd_zero h⟩
        rw [this]
        exact G.even_card_odd_degree_vertices
      obtain ⟨L', hL'⟩ := ih (pivG (pend G z) (some x)) (by omega)
      obtain ⟨L₁, hL₁⟩ := L'.reroute_piv (some x)
      obtain ⟨L₂, hL₂, -⟩ := L₁.dropPendant (w := none) (z := some z) pend_adj_none
      obtain ⟨L₃, hL₃⟩ : ∃ L₃ : LDecomp (G.map (Function.Embedding.some : V ↪ Option V)),
          L₃.pieces.length ≤ L₁.pieces.length := by
        rw [← pend_deleteEdges]; exact ⟨L₂, hL₂⟩
      obtain ⟨L, hL, -⟩ := L₃.ofMapSome
      refine ⟨L, ?_⟩
      obtain ⟨k, hk⟩ := hσeven
      omega

/-- **Lovász (1968).** Every graph decomposes into at most `σ/2` paths and cycles, `σ` the
number of non-isolated vertices. -/
theorem lovasz_sigma {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pcNumber G ≤ sigma G / 2 := by
  obtain ⟨L, hL⟩ := lovasz_aux _ G le_rfl
  exact L.pcNumber_le.trans hL

/-- **Lovász (1968).** A graph on `n` vertices decomposes into at most `⌊n/2⌋` paths and
cycles. -/
theorem lovasz {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pcNumber G ≤ Fintype.card V / 2 :=
  (lovasz_sigma G).trans (Nat.div_le_div_right sigma_le_card)

/-- With at most one even vertex, exactly `⌊n/2⌋` pieces are needed. -/
theorem pcNumber_eq_of_one_even {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #({v | Even (G.degree v)} : Finset V) ≤ 1) :
    pcNumber G = Fintype.card V / 2 :=
  le_antisymm (lovasz G) (half_le_pcNumber h)

/-- **Gallai's conjecture for graphs with at most one even vertex** (Lovász): such a graph,
connected or not, splits into at most `⌊n/2⌋` paths. In an optimal Lovász decomposition every
odd vertex needs a path end, which already uses up all `⌊n/2⌋` pieces, so there is no cycle. -/
theorem pathNumber_le_of_one_even {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #({v | Even (G.degree v)} : Finset V) ≤ 1) :
    pathNumber G ≤ Fintype.card V / 2 := by
  obtain ⟨D, hD⟩ := pcNumber_spec (G := G)
  have hl := lovasz G
  have hodd := D.card_odd_le
  have hsplit : #({v | Even (G.degree v)} : Finset V) + oddCount G = Fintype.card V := by
    rw [oddCount, ← card_univ, ← card_filter_add_card_filter_not
      (s := univ) (p := fun v ↦ Even (G.degree v))]
    congr 2
    ext v; simp [Nat.not_even_iff_odd]
  obtain ⟨k, hk⟩ := G.even_card_odd_degree_vertices
  have hk' : oddCount G = k + k := hk
  simp only [PCDecomposition.size] at hD
  have hc : D.cycles = [] := by
    rw [← List.length_eq_zero_iff]
    omega
  let P : PathDecomposition G :=
    ⟨D.paths, by simpa [hc] using D.nodup, fun e he ↦ (D.covers e he).resolve_right (by simp [hc])⟩
  exact (Gallai.pathNumber_le P).trans (by show D.paths.length ≤ _; omega)

end Gallai
