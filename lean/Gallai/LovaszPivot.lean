import Gallai.RerouteGlobal

/-!
# Lovász: deleting the edges from `x` to its even neighbours

Paper: vault `Proofs/Lovász paths and cycles.md`, Step 2. For a vertex `x`, `pivR G x` is the
set of even neighbours of `x`, and `pivG G x` is `G` without the edges from `x` to them. Facts:
* every neighbour of `x` is odd in `pivG G x` (`odd_degree_pivG`), so `LDecomp.reroute`
  applies;
* `|E|` drops by `#pivR` (`card_edgeFinset_pivG`);
* only `x` can become isolated (`degree_pivG_ne_zero`).
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The even neighbours of `x`. -/
def pivR (x : V) : Finset V := (G.neighborFinset x).filter fun a ↦ Even (G.degree a)

/-- `G` without the edges from `x` to its even neighbours. -/
def pivG (x : V) : SimpleGraph V := G.deleteEdges ↑((pivR G x).image fun a ↦ s(a, x))

instance (x : V) : DecidableRel (pivG G x).Adj := by
  unfold pivG; infer_instance

variable {G}

theorem mem_pivR {x a : V} : a ∈ pivR G x ↔ G.Adj a x ∧ Even (G.degree a) := by
  simp [pivR, mem_neighborFinset, G.adj_comm]

theorem pivG_le (x : V) : pivG G x ≤ G := deleteEdges_le _

theorem pivG_adj {x u v : V} : (pivG G x).Adj u v ↔
    G.Adj u v ∧ ¬ ((u ∈ pivR G x ∧ v = x) ∨ (v ∈ pivR G x ∧ u = x)) := by
  simp only [pivG, deleteEdges_adj, coe_image, Set.mem_image, mem_coe, not_exists, not_and]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact hn u hu rfl
    · exact hn v hv Sym2.eq_swap
  · rintro ⟨h, hn⟩
    refine ⟨h, fun a ha hax ↦ ?_⟩
    rcases Sym2.eq_iff.mp hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn (Or.inl ⟨ha, rfl⟩)
    · exact hn (Or.inr ⟨ha, rfl⟩)

theorem not_adj_pivG {x a : V} (ha : a ∈ pivR G x) : ¬ (pivG G x).Adj a x :=
  fun h ↦ (pivG_adj.mp h).2 (Or.inl ⟨ha, rfl⟩)

theorem edge_pivG {x : V} :
    ∀ e ∈ G.edgeSet, e ∈ (pivG G x).edgeSet ∨ ∃ a ∈ pivR G x, e = s(a, x) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : (pivG G x).Adj u v
    · exact Or.inl h
    · rw [pivG_adj, not_and, not_not] at h
      rcases h he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inr ⟨v, hv, Sym2.eq_swap⟩

/-- Away from `x`, a vertex loses one edge if it is an even neighbour of `x`. -/
theorem degree_pivG_of_ne {x v : V} (hv : v ≠ x) :
    (pivG G x).degree v + (if v ∈ pivR G x then 1 else 0) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hnb : (pivG G x).neighborFinset v =
      (G.neighborFinset v).filter fun w ↦ ¬ (v ∈ pivR G x ∧ w = x) := by
    ext w
    simp only [mem_neighborFinset, mem_filter, pivG_adj]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun h' ↦ hn (Or.inl h')⟩
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      rintro (h' | ⟨-, rfl⟩)
      · exact hn h'
      · exact hv rfl
  rw [hnb, ← card_filter_add_card_filter_not (s := G.neighborFinset v)
    (p := fun w ↦ ¬ (v ∈ pivR G x ∧ w = x))]
  congr 1
  simp only [not_not]
  split_ifs with hvR
  · rw [eq_comm, card_eq_one]
    refine ⟨x, ?_⟩
    ext w
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨-, -, rfl⟩; rfl
    · rintro rfl; exact ⟨(mem_pivR.mp hvR).1, hvR, rfl⟩
  · rw [eq_comm, card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨h, -⟩
    exact hvR h

/-- At `x`, the even neighbours are gone. -/
theorem degree_pivG_self (x : V) : (pivG G x).degree x + #(pivR G x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hnb : (pivG G x).neighborFinset x = (G.neighborFinset x).filter fun w ↦ w ∉ pivR G x := by
    ext w
    simp only [mem_neighborFinset, mem_filter, pivG_adj]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun h' ↦ hn (Or.inr ⟨h', by trivial⟩)⟩
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      rintro (⟨-, rfl⟩ | ⟨h', -⟩)
      · exact h.ne rfl
      · exact hn h'
  have hR : (G.neighborFinset x).filter (fun w ↦ ¬ w ∉ pivR G x) = pivR G x := by
    ext w
    simp only [mem_filter, not_not, mem_neighborFinset, mem_pivR]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.symm, h⟩⟩
  rw [hnb]
  have h2 := card_filter_add_card_filter_not (s := G.neighborFinset x)
    (p := fun w ↦ w ∉ pivR G x)
  rw [hR] at h2
  exact h2

/-- **Every neighbour of `x` is odd after the deletion.** -/
theorem odd_degree_pivG {x a : V} (ha : G.Adj a x) : Odd ((pivG G x).degree a) := by
  have h := degree_pivG_of_ne (G := G) ha.ne
  by_cases haR : a ∈ pivR G x
  · rw [if_pos haR] at h
    have hev := (mem_pivR.mp haR).2
    rw [← h] at hev
    exact (Nat.even_add_one.mp hev) |> Nat.not_even_iff_odd.mp
  · rw [if_neg haR, add_zero] at h
    rw [h]
    exact Nat.not_even_iff_odd.mp fun he ↦ haR (mem_pivR.mpr ⟨ha, he⟩)

/-- Only `x` can become isolated: an even neighbour had degree at least 2. -/
theorem degree_pivG_ne_zero {x v : V} (hv : v ≠ x) (h : G.degree v ≠ 0) :
    (pivG G x).degree v ≠ 0 := by
  have hd := degree_pivG_of_ne (G := G) hv
  split_ifs at hd with hvR
  · obtain ⟨k, hk⟩ := (mem_pivR.mp hvR).2
    omega
  · omega

/-- `|E|` drops by the number of even neighbours. -/
theorem card_edgeFinset_pivG (x : V) :
    #(pivG G x).edgeFinset + #(pivR G x) = #G.edgeFinset := by
  have hEq : G.edgeFinset = (pivG G x).edgeFinset ∪ (pivR G x).image fun a ↦ s(a, x) := by
    ext e
    simp only [mem_edgeFinset, mem_union, mem_image]
    constructor
    · intro he
      rcases edge_pivG (x := x) e he with h | ⟨a, ha, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact edgeSet_mono (pivG_le x) h
      · exact (mem_pivR.mp ha).1
  rw [hEq, card_union_of_disjoint, card_image_of_injective]
  · intro a b hab
    exact Sym2.congr_left.mp hab
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he'
    exact not_adj_pivG ha (mem_edgeFinset.mp he)

theorem sigma_pivG_le (x : V) : sigma (pivG G x) ≤ sigma G := by
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  intro h0
  have := (pivG G x).degree_le_of_le (pivG_le x) (v := v)
  omega

theorem sigma_le_sigma_pivG (x : V) : sigma G ≤ sigma (pivG G x) + 1 := by
  calc sigma G ≤ #(({v | (pivG G x).degree v ≠ 0} : Finset V) ∪ {x}) := by
        apply card_le_card
        intro v hv
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hv ⊢
        by_cases hvx : v = x
        · exact Or.inr hvx
        · exact Or.inl (degree_pivG_ne_zero hvx hv)
    _ ≤ sigma (pivG G x) + 1 := card_union_le _ _

theorem sigma_le_sigma_pivG_of_ne_zero {x : V} (hx : (pivG G x).degree x ≠ 0) :
    sigma G ≤ sigma (pivG G x) := by
  apply card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  by_cases hvx : v = x
  · exact hvx ▸ hx
  · exact degree_pivG_ne_zero hvx hv

/-- The rerouting step, at `x`. -/
theorem LDecomp.reroute_piv (x : V) (L : LDecomp (pivG G x)) :
    ∃ L₁ : LDecomp G, L₁.pieces.length = L.pieces.length :=
  LDecomp.reroute (pivG_le x) x (pivR G x) (fun _ ha ↦ (mem_pivR.mp ha).1)
    (fun _ ha ↦ not_adj_pivG ha) (fun e he ↦ edge_pivG e he) (fun _ ha ↦ odd_degree_pivG ha) L

end Gallai
