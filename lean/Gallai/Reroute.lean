import Gallai.ListPieces

/-!
# Lovász's rerouting step: one piece

Paper: vault `Proofs/Lovász paths and cycles.md`, Step 4. A path `p` of `G'` either passes
through the special vertex `x` or not. Some of its two ends (`uh`: the head, `ul`: the last
vertex) get a new edge to `x`. Then:
* if `x ∈ p`, split `p = A ++ x :: B`. A new edge at the head reverses `A`
  (`a…c x … ↦ c…a x …`), which gives up the edge `c x`. A new edge at the last vertex reverses
  `B`.
* if `x ∉ p`, prepend and/or append `x`. With both, it closes into a cycle.

`newOpen x p uh ul` is the new piece. This file proves that it is a path or cycle
(`isPiece_newOpen`), which edges it keeps, gains and gives up, and its length.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Edges around a split point -/

theorem edgesOf_cons (x : V) (B : List V) :
    edgesOf (x :: B) = (B.head?.map fun y ↦ s(x, y)).toList ++ edgesOf B := by
  cases B <;> rfl

theorem edgesOf_concat : ∀ (A : List V) (x : V),
    edgesOf (A ++ [x]) = edgesOf A ++ (A.getLast?.map fun y ↦ s(y, x)).toList
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, x => by
    have ih := edgesOf_concat (b :: t) x
    simp only [List.cons_append, edgesOf_cons_cons] at ih ⊢
    rw [ih, List.getLast?_cons_cons]

theorem mem_edgesOf_split (A B : List V) (x : V) (e : Sym2 V) :
    e ∈ edgesOf (A ++ x :: B) ↔ e ∈ edgesOf A ∨ e ∈ edgesOf B ∨
      (∃ y ∈ A.getLast?, e = s(y, x)) ∨ (∃ y ∈ B.head?, e = s(x, y)) := by
  rw [edgesOf_append_cons, edgesOf_concat, edgesOf_cons]
  cases A.getLast? <;> cases B.head? <;> simp <;> tauto

theorem mem_edgesOf_reverse {l : List V} {e : Sym2 V} :
    e ∈ edgesOf l.reverse ↔ e ∈ edgesOf l := by
  rw [edgesOf_reverse, List.mem_reverse]

/-! ### Splitting at `x` -/

/-- The part of `p` before `x`. -/
def before (x : V) (p : List V) : List V := p.takeWhile fun v ↦ decide (v ≠ x)

/-- The part of `p` after `x`. -/
def after (x : V) (p : List V) : List V := (p.dropWhile fun v ↦ decide (v ≠ x)).tail

theorem split_of_mem {x : V} : ∀ {p : List V}, x ∈ p →
    p = before x p ++ x :: after x p ∧ x ∉ before x p
  | [], h => by simp at h
  | a :: t, h => by
    by_cases hax : a = x
    · subst hax
      simp [before, after]
    · have ht : x ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hax
        · exact h
      obtain ⟨h1, h2⟩ := split_of_mem ht
      have hb : before x (a :: t) = a :: before x t := by simp [before, hax]
      have ha : after x (a :: t) = after x t := by simp [after, hax]
      rw [hb, ha]
      refine ⟨by rw [List.cons_append, ← h1], ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h ↦ hax h.symm, h2⟩

theorem before_after_of_eq {x : V} : ∀ {A : List V} (B : List V), x ∉ A →
    before x (A ++ x :: B) = A ∧ after x (A ++ x :: B) = B
  | [], B, _ => by simp [before, after]
  | a :: A, B, h => by
    have hax : a ≠ x := fun h' ↦ h (h' ▸ List.mem_cons_self)
    have ih := before_after_of_eq (A := A) B (fun h' ↦ h (List.mem_cons_of_mem _ h'))
    simp only [before, after, List.cons_append, List.takeWhile_cons, List.dropWhile_cons,
      ne_eq, hax, not_false_eq_true, decide_true] at ih ⊢
    exact ⟨by simpa using ih.1, ih.2⟩

/-- Read backwards, the vertex before `x` is the first vertex after `x`. -/
theorem before_reverse {x : V} {p : List V} (hp : p.Nodup) (hx : x ∈ p) :
    before x p.reverse = (after x p).reverse ∧ after x p.reverse = (before x p).reverse := by
  obtain ⟨h1, h2⟩ := split_of_mem hx
  have hrev : p.reverse = (after x p).reverse ++ x :: (before x p).reverse := by
    conv_lhs => rw [h1]
    simp
  have hxa : x ∉ (after x p).reverse := by
    rw [List.mem_reverse]
    intro hxa
    rw [h1] at hp
    have := (List.nodup_append.mp hp).2.1
    exact (List.nodup_cons.mp this).1 hxa
  rw [hrev]
  exact before_after_of_eq _ hxa

/-! ### The new piece -/

/-- Reverse `l` if `b`. -/
def revIf (b : Bool) (l : List V) : List V := if b then l.reverse else l

@[simp] theorem revIf_false (l : List V) : revIf false l = l := rfl
@[simp] theorem revIf_true (l : List V) : revIf true l = l.reverse := rfl

/-- The new piece made from the path `p` (see the module docstring). -/
def newOpen (x : V) (p : List V) (uh ul : Bool) : List V × Bool :=
  if x ∈ p then (revIf uh (before x p) ++ x :: revIf ul (after x p), false)
  else match uh, ul with
    | true, true => (x :: p, true)
    | true, false => (x :: p, false)
    | false, true => (p ++ [x], false)
    | false, false => (p, false)

theorem newOpen_of_mem {x : V} {p : List V} (uh ul : Bool) (hx : x ∈ p) :
    newOpen x p uh ul = (revIf uh (before x p) ++ x :: revIf ul (after x p), false) :=
  if_pos hx

theorem newOpen_of_not_mem {x : V} {p : List V} (uh ul : Bool) (hx : x ∉ p) :
    newOpen x p uh ul = match uh, ul with
      | true, true => (x :: p, true)
      | true, false => (x :: p, false)
      | false, true => (p ++ [x], false)
      | false, false => (p, false) :=
  if_neg hx

theorem perm_revIf (b : Bool) (l : List V) : List.Perm (revIf b l) l := by
  cases b
  · exact List.Perm.refl _
  · exact List.reverse_perm l

theorem length_revIf (b : Bool) (l : List V) : (revIf b l).length = l.length :=
  (perm_revIf b l).length_eq

theorem isChain_revIf {G : SimpleGraph V} (b : Bool) {l : List V} (h : l.IsChain G.Adj) :
    (revIf b l).IsChain G.Adj := by
  cases b
  · exact h
  · exact List.isChain_reverse.mpr (h.imp fun _ _ h ↦ h.symm)

theorem mem_edgesOf_revIf {b : Bool} {l : List V} {e : Sym2 V} :
    e ∈ edgesOf (revIf b l) ↔ e ∈ edgesOf l := by
  cases b
  · rfl
  · exact mem_edgesOf_reverse

theorem isPiece_newOpen {G' G₁ : SimpleGraph V} (hle : G' ≤ G₁) {x : V} {p : List V}
    {uh ul : Bool} (hp : IsPiece G' (p, false))
    (huh : uh = true → ∀ a ∈ p.head?, G₁.Adj a x)
    (hul : ul = true → ∀ a ∈ p.getLast?, G₁.Adj a x) :
    IsPiece G₁ (newOpen x p uh ul) := by
  obtain ⟨hnd, hch, hlen⟩ := hp
  have hch₁ : p.IsChain G₁.Adj := hch.imp fun _ _ h ↦ hle h
  by_cases hx : x ∈ p
  · rw [newOpen_of_mem uh ul hx]
    obtain ⟨hsplit, -⟩ := split_of_mem hx
    set A := before x p
    set B := after x p
    have hperm : List.Perm (revIf uh A ++ x :: revIf ul B) p := by
      rw [hsplit]
      exact (perm_revIf uh A).append ((perm_revIf ul B).cons x)
    have hcA : A.IsChain G₁.Adj := by
      rw [hsplit] at hch₁; exact hch₁.left_of_append
    have hcxB : (x :: B).IsChain G₁.Adj := by
      rw [hsplit] at hch₁; exact hch₁.right_of_append
    have hjoin : ∀ y ∈ A.getLast?, G₁.Adj y x := by
      have h := hch₁
      rw [hsplit, List.isChain_append] at h
      intro y hy
      exact h.2.2 y hy x (by simp)
    have hheadA : ∀ y ∈ A.head?, p.head? = some y := by
      intro y hy
      rw [hsplit]
      cases hA : A with
      | nil => rw [hA] at hy; simp at hy
      | cons a t => rw [hA] at hy; simpa using hy
    have hlastB : ∀ y ∈ B.getLast?, p.getLast? = some y := by
      intro y hy
      rw [Option.mem_def] at hy
      rw [hsplit, List.getLast?_append_cons]
      simp [List.getLast?_cons, hy]
    refine ⟨hperm.nodup_iff.mpr hnd, ?_, by rw [hperm.length_eq]; exact hlen⟩
    rw [List.isChain_append]
    refine ⟨isChain_revIf uh hcA, ?_, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, isChain_revIf ul hcxB.tail⟩
      cases ul
      · simp only [revIf_false] at hy
        exact (List.isChain_cons.mp hcxB).1 y hy
      · simp only [revIf_true, List.head?_reverse] at hy
        exact (hul rfl y (hlastB y hy)).symm
    · intro y hy z hz
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      cases uh
      · exact hjoin y hy
      · simp only [revIf_true, List.getLast?_reverse] at hy
        exact huh rfl y (hheadA y hy)
  · rw [newOpen_of_not_mem uh ul hx]
    have hnd' : (p ++ [x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, by simp, fun a ha b hb hab ↦ ?_⟩
      rw [List.mem_singleton] at hb
      exact hx (hb ▸ hab ▸ ha)
    cases uh <;> cases ul
    · exact ⟨hnd, hch₁, hlen⟩
    · show IsPiece G₁ (p ++ [x], false)
      refine ⟨hnd', ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
      rw [List.isChain_append]
      refine ⟨hch₁, by simp, fun y hy z hz ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact hul rfl y hy
    · show IsPiece G₁ (x :: p, false)
      refine ⟨List.nodup_cons.mpr ⟨hx, hnd⟩, ?_, by simp only [List.length_cons]; omega⟩
      rw [List.isChain_cons]
      exact ⟨fun y hy ↦ (huh rfl y hy).symm, hch₁⟩
    · show IsPiece G₁ (x :: p, true)
      refine ⟨List.nodup_cons.mpr ⟨hx, hnd⟩, ?_, by simp only [List.length_cons]; omega⟩
      show (x :: (p ++ [x])).IsChain G₁.Adj
      rw [List.isChain_cons]
      refine ⟨fun y hy ↦ (huh rfl y ?_).symm, ?_⟩
      · cases p with
        | nil => simp at hlen
        | cons a t => simpa using hy
      · rw [List.isChain_append]
        refine ⟨hch₁, by simp, fun y hy z hz ↦ ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hz
        exact hul rfl y hy

/-- Old edges stay, except the edges at `x` that a new edge replaces. -/
theorem mem_newOpen_of_mem {x : V} {p : List V} {uh ul : Bool} {e : Sym2 V}
    (he : e ∈ edgesOf p) :
    e ∈ pieceEdges (newOpen x p uh ul) ∨
      (x ∈ p ∧ ((uh = true ∧ ∃ y ∈ (before x p).getLast?, e = s(y, x)) ∨
        (ul = true ∧ ∃ y ∈ (after x p).head?, e = s(x, y)))) := by
  by_cases hx : x ∈ p
  · rw [newOpen_of_mem uh ul hx]
    obtain ⟨hsplit, -⟩ := split_of_mem hx
    rw [hsplit, mem_edgesOf_split] at he
    simp only [pieceEdges, mem_edgesOf_split, mem_edgesOf_revIf]
    rcases he with he | he | he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr (Or.inl he))
    · cases uh
      · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa using he))))
      · exact Or.inr ⟨hx, Or.inl ⟨rfl, he⟩⟩
    · cases ul
      · exact Or.inl (Or.inr (Or.inr (Or.inr (by simpa using he))))
      · exact Or.inr ⟨hx, Or.inr ⟨rfl, he⟩⟩
  · rw [newOpen_of_not_mem uh ul hx]
    left
    cases uh <;> cases ul
    · exact he
    · show e ∈ edgesOf (p ++ [x])
      rw [edgesOf_concat]
      exact List.mem_append_left _ he
    · show e ∈ edgesOf (x :: p)
      rw [edgesOf_cons]
      exact List.mem_append_right _ he
    · show e ∈ edgesOf (x :: (p ++ [x]))
      rw [edgesOf_cons, edgesOf_concat]
      simp [he]

/-- The new edge at the head is there. -/
theorem head_mem_newOpen {x : V} {p : List V} {ul : Bool} {a : V} (ha : p.head? = some a)
    (hax : a ≠ x) : s(a, x) ∈ pieceEdges (newOpen x p true ul) := by
  by_cases hx : x ∈ p
  · rw [newOpen_of_mem true ul hx]
    obtain ⟨hsplit, -⟩ := split_of_mem hx
    simp only [pieceEdges, mem_edgesOf_split, revIf_true, List.getLast?_reverse]
    right; right; left
    refine ⟨a, ?_, rfl⟩
    cases hA : before x p with
    | nil =>
      rw [hsplit, hA] at ha
      simp at ha
      exact absurd ha.symm hax
    | cons b t =>
      rw [hsplit, hA] at ha
      simpa using ha
  · rw [newOpen_of_not_mem true ul hx]
    cases ul
    · show s(a, x) ∈ edgesOf (x :: p)
      rw [edgesOf_cons]
      simp [ha, Sym2.eq_swap]
    · show s(a, x) ∈ edgesOf (x :: (p ++ [x]))
      rw [edgesOf_cons]
      simp [ha, Sym2.eq_swap]

/-- The new edge at the last vertex is there. -/
theorem last_mem_newOpen {x : V} {p : List V} {uh : Bool} {a : V} (ha : p.getLast? = some a)
    (hax : a ≠ x) : s(a, x) ∈ pieceEdges (newOpen x p uh true) := by
  by_cases hx : x ∈ p
  · rw [newOpen_of_mem uh true hx]
    obtain ⟨hsplit, -⟩ := split_of_mem hx
    simp only [pieceEdges, mem_edgesOf_split, revIf_true, List.head?_reverse]
    right; right; right
    refine ⟨a, ?_, Sym2.eq_swap⟩
    rw [hsplit, List.getLast?_append_cons] at ha
    cases hB : after x p with
    | nil =>
      rw [hB] at ha
      simp at ha
      exact absurd ha.symm hax
    | cons b t =>
      rw [hB] at ha
      simpa [List.getLast?_cons_cons] using ha
  · rw [newOpen_of_not_mem uh true hx]
    cases uh
    · show s(a, x) ∈ edgesOf (p ++ [x])
      rw [edgesOf_concat]
      simp [ha]
    · show s(a, x) ∈ edgesOf (x :: (p ++ [x]))
      rw [edgesOf_cons, edgesOf_concat]
      simp [ha]

/-- Lengths: unchanged through `x`, plus one per new edge otherwise. -/
theorem length_newOpen {x : V} {p : List V} (uh ul : Bool) (hp : p ≠ []) :
    (pieceEdges (newOpen x p uh ul)).length =
      (edgesOf p).length + if x ∈ p then 0 else (if uh then 1 else 0) + (if ul then 1 else 0) := by
  have hl : 1 ≤ p.length := List.length_pos_iff.mpr hp
  by_cases hx : x ∈ p
  · rw [newOpen_of_mem uh ul hx, if_pos hx]
    obtain ⟨hsplit, -⟩ := split_of_mem hx
    simp only [pieceEdges, length_edgesOf, List.length_append, List.length_cons, length_revIf]
    conv_rhs => rw [hsplit]
    simp only [List.length_append, List.length_cons]
    omega
  · rw [newOpen_of_not_mem uh ul hx, if_neg hx]
    cases uh <;> cases ul <;> simp [pieceEdges, length_edgesOf] <;> omega

end Gallai
