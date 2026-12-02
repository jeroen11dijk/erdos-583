import Gallai.RerouteGlobal

/-!
# Preparations for Pyber's theorem

* `LDecomp.ncyc`: the number of closed pieces (cycles).
* `isChain_of_edgesOf`: a list whose consecutive pairs are edges is a chain.
* `LDecomp.rotate`: a cycle can be re-listed to start at any of its vertices.
* small list-sum and count facts used by the exchange argument.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

/-- A list whose consecutive pairs are all edges of `G` is a chain. -/
theorem isChain_of_edgesOf {G : SimpleGraph V} :
    ∀ {l : List V}, (∀ e ∈ edgesOf l, e ∈ G.edgeSet) → l.IsChain G.Adj
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    refine List.isChain_cons_cons.mpr ⟨h s(a, b) (by simp [edgesOf]), ?_⟩
    exact isChain_of_edgesOf fun e he ↦ h e (by simp [edgesOf, he])

/-- Pointwise permutations give a permutation of the `flatMap`. -/
theorem perm_flatMap_of_perm {α β : Type*} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, List.Perm (f a) (g a)) → List.Perm (l.flatMap f) (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append
      (perm_flatMap_of_perm fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- Rotating a cycle list by one vertex permutes its edges. -/
theorem pieceEdges_rot1 (a : V) {t : List V} (ht : t ≠ []) :
    List.Perm (pieceEdges (t ++ [a], true)) (pieceEdges (a :: t, true)) := by
  obtain ⟨h, t', rfl⟩ := List.exists_cons_of_ne_nil ht
  show List.Perm (edgesOf ((h :: t' ++ [a]) ++ [h])) (edgesOf (a :: (h :: t' ++ [a])))
  rw [edgesOf_concat, edgesOf_cons]
  have hl : (h :: t' ++ [a]).getLast? = some a := by
    rw [List.getLast?_eq_some_getLast (by simp)]; simp
  have hh : (h :: t' ++ [a]).head? = some h := rfl
  rw [hl, hh]
  simp only [Option.map_some, Option.toList_some, List.singleton_append]
  rw [Sym2.eq_swap]
  exact List.perm_append_singleton _ _

/-- Rotating a cycle list to start at `x` permutes its edges. -/
theorem pieceEdges_rotate {x : V} : ∀ (A B : List V),
    List.Perm (pieceEdges (x :: B ++ A, true)) (pieceEdges (A ++ x :: B, true))
  | [], B => by simp
  | a :: A, B => by
    have ih := pieceEdges_rotate (x := x) A (B ++ [a])
    have h1 : x :: (B ++ [a]) ++ A = x :: B ++ a :: A := by simp
    have h2 : A ++ x :: (B ++ [a]) = (A ++ x :: B) ++ [a] := by simp
    rw [h1, h2] at ih
    refine ih.trans ?_
    rw [show a :: A ++ x :: B = a :: (A ++ x :: B) from rfl]
    exact pieceEdges_rot1 a (by simp)

/-- The number of closed pieces. -/
def LDecomp.ncyc {G : SimpleGraph V} (L : LDecomp G) : ℕ := L.pieces.countP fun q ↦ q.2

variable [Fintype V]

/-- **Re-list a cycle to start at `x`.** -/
theorem LDecomp.rotate {G : SimpleGraph V} (L : LDecomp G) {c : List V} (hc : (c, true) ∈ L.pieces)
    {x : V} (hx : x ∈ c) : ∃ (L' : LDecomp G) (m : List V), (x :: m, true) ∈ L'.pieces ∧
      L'.pieces.length = L.pieces.length ∧ L'.ncyc = L.ncyc ∧ ∀ w ∈ m, w ∈ c := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  let g : List V × Bool → List V × Bool :=
    fun q ↦ if q = (A ++ x :: B, true) then (x :: B ++ A, true) else q
  have hg : ∀ q, List.Perm (pieceEdges (g q)) (pieceEdges q) := fun q ↦ by
    simp only [g]
    split_ifs with h
    · rw [h]; exact pieceEdges_rotate A B
    · exact List.Perm.refl _
  have hg2 : ∀ q, (g q).2 = q.2 := fun q ↦ by
    simp only [g]; split_ifs with h <;> simp [h]
  have hvalid : IsPiece G (x :: B ++ A, true) := by
    obtain ⟨hnd, -, hlen⟩ := L.valid _ hc
    have hperm : List.Perm (x :: B ++ A) (A ++ x :: B) := by
      rw [List.cons_append]
      exact (List.perm_middle.trans (List.perm_append_comm.cons x)).symm.trans
        (by simp)
    refine ⟨hperm.nodup_iff.mpr hnd, isChain_of_edgesOf fun e he ↦ ?_, by
      rw [hperm.length_eq]; exact hlen⟩
    exact pieceEdges_subset (L.valid _ hc) e ((pieceEdges_rotate A B).subset he)
  refine ⟨⟨L.pieces.map g, ?_, ?_, ?_⟩, B ++ A, ?_, by simp, ?_, ?_⟩
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    simp only [g]
    split_ifs with h
    · exact hvalid
    · exact L.valid _ hq₀
  · rw [List.flatMap_map]
    exact (perm_flatMap_of_perm fun q _ ↦ hg q).nodup_iff.mpr L.nodup
  · intro e he
    obtain ⟨q, hq, heq⟩ := L.covers e he
    exact ⟨g q, List.mem_map_of_mem hq, (hg q).symm.subset heq⟩
  · exact List.mem_map.mpr ⟨_, hc, by simp [g]⟩
  · simp only [LDecomp.ncyc, List.countP_map]
    exact List.countP_congr fun q _ ↦ by simp [Function.comp, hg2]
  · intro w hw
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    tauto

/-- A sum over a duplicate-free list where only `q₀` can contribute. -/
theorem sum_map_single {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {q₀ : α}
    (hq₀ : q₀ ∈ l) (f : α → ℕ) (hf : ∀ q ∈ l, q ≠ q₀ → f q = 0) : (l.map f).sum = f q₀ := by
  have hp := List.perm_cons_erase hq₀
  rw [(hp.map f).sum_eq, List.map_cons, List.sum_cons]
  have : ((l.erase q₀).map f).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    have hne : q ≠ q₀ := fun h ↦ by
      subst h; exact (List.Nodup.not_mem_erase hl) hq
    exact hf q (List.mem_of_mem_erase hq) hne
  rw [this, add_zero]

/-- Removing one element from the count. -/
theorem countP_add_one {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {q₀ : α}
    (hq₀ : q₀ ∈ l) (p : α → Bool) (hp : p q₀ = true) :
    l.countP (fun q ↦ p q && decide (q ≠ q₀)) + 1 = l.countP p := by
  have hperm := List.perm_cons_erase hq₀
  rw [hperm.countP_eq, hperm.countP_eq, List.countP_cons, List.countP_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
    if_false, add_zero, hp, if_true]
  congr 1
  refine List.countP_congr fun q hq ↦ ?_
  have hne : q ≠ q₀ := fun h ↦ by subst h; exact (List.Nodup.not_mem_erase hl) hq
  simp [hne]

end Gallai
