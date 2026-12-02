import Gallai.PathsCycles

/-!
# Paths and cycles as vertex lists

Lovász's proof cuts and re-glues paths. That is easy on vertex lists and awkward on `Walk`s,
so for the Lovász part we use:
* an **open piece** `(l, false)`: a path, `l` its vertices in order;
* a **closed piece** `(l, true)`: a cycle, `l` its vertices once around (the edge from the last
  vertex back to the first is implied).

`LDecomp G` is a decomposition into such pieces, and `LDecomp.pcNumber_le` turns one into a
`PCDecomposition` (via Mathlib's `Walk.ofSupport`), so `pcNumber G ≤ #pieces`.
`LDecomp.exists_end_of_odd`: an odd vertex is an end of some open piece.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

/-! ### Edges of a vertex list -/

/-- The edges between consecutive vertices of a list. -/
def edgesOf : List V → List (Sym2 V)
  | a :: b :: t => s(a, b) :: edgesOf (b :: t)
  | _ => []

@[simp] theorem edgesOf_nil : edgesOf ([] : List V) = [] := rfl
@[simp] theorem edgesOf_single (a : V) : edgesOf [a] = [] := rfl
@[simp] theorem edgesOf_cons_cons (a b : V) (t : List V) :
    edgesOf (a :: b :: t) = s(a, b) :: edgesOf (b :: t) := rfl

theorem length_edgesOf : ∀ l : List V, (edgesOf l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [length_edgesOf (b :: t)]

theorem mem_of_mem_edgesOf : ∀ {l : List V} {e : Sym2 V}, e ∈ edgesOf l → ∀ v ∈ e, v ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, e, h => by
    intro v hv
    rw [edgesOf_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_edgesOf h v hv)

theorem edgesOf_subset (G : SimpleGraph V) :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ e ∈ edgesOf l, e ∈ G.edgeSet
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: t, hc, e, h => by
    rw [List.isChain_cons_cons] at hc
    rw [edgesOf_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hc.1
    · exact edgesOf_subset G hc.2 e h

theorem nodup_edgesOf : ∀ {l : List V}, l.Nodup → (edgesOf l).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
    rw [edgesOf_cons_cons, List.nodup_cons]
    have h' := List.nodup_cons.mp h
    exact ⟨fun he ↦ h'.1 (mem_of_mem_edgesOf he a (Sym2.mem_mk_left a b)), nodup_edgesOf h'.2⟩

theorem edgesOf_append_cons : ∀ (l : List V) (x : V) (m : List V),
    edgesOf (l ++ x :: m) = edgesOf (l ++ [x]) ++ edgesOf (x :: m)
  | [], x, m => by simp
  | [a], x, m => by simp
  | a :: b :: t, x, m => by
    have ih := edgesOf_append_cons (b :: t) x m
    simp only [List.cons_append] at ih ⊢
    simp [ih]

theorem edgesOf_reverse : ∀ l : List V, edgesOf l.reverse = (edgesOf l).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := edgesOf_reverse (b :: t)
    have h1 : (a :: b :: t).reverse = t.reverse ++ b :: [a] := by simp
    have h2 : (b :: t).reverse = t.reverse ++ [b] := by simp
    rw [h1, edgesOf_append_cons, ← h2, ih]
    simp [Sym2.eq_swap]

/-- In `l ++ [a]` with `a ∉ l`, the only edge at `a` is the last one. -/
theorem eq_of_mem_edgesOf_concat {a : V} :
    ∀ {l : List V} (hl : l ≠ []), a ∉ l → ∀ e ∈ edgesOf (l ++ [a]), a ∈ e →
      e = s(l.getLast hl, a)
  | [], hl, _, _, _, _ => absurd rfl hl
  | [b], _, _, e, he, _ => by simpa using he
  | b :: c :: t, _, ha, e, he, hae => by
    simp only [List.cons_append, edgesOf_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exfalso
      rcases Sym2.mem_iff.mp hae with rfl | rfl <;> simp at ha
    · rw [List.getLast_cons_cons]
      exact eq_of_mem_edgesOf_concat (List.cons_ne_nil c t) (fun h ↦ ha (by simp_all)) e
        (by simpa using he) hae

/-! ### Pieces -/

/-- The edges of a piece: consecutive pairs, plus the closing edge for a cycle. -/
def pieceEdges : List V × Bool → List (Sym2 V)
  | (l, false) => edgesOf l
  | (l, true) => edgesOf (l ++ l.take 1)

/-- A valid piece in `G`: a path with at least one edge, or a cycle of length at least 3. -/
def IsPiece (G : SimpleGraph V) : List V × Bool → Prop
  | (l, false) => l.Nodup ∧ l.IsChain G.Adj ∧ 2 ≤ l.length
  | (l, true) => l.Nodup ∧ (l ++ l.take 1).IsChain G.Adj ∧ 3 ≤ l.length

theorem IsPiece.mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    ∀ {p : List V × Bool}, IsPiece G p → IsPiece H p
  | (_, false), ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂.imp fun _ _ h ↦ hGH h, h₃⟩
  | (_, true), ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂.imp fun _ _ h ↦ hGH h, h₃⟩

theorem pieceEdges_subset {G : SimpleGraph V} :
    ∀ {p : List V × Bool}, IsPiece G p → ∀ e ∈ pieceEdges p, e ∈ G.edgeSet
  | (_, false), h => edgesOf_subset G h.2.1
  | (_, true), h => edgesOf_subset G h.2.1

/-- A cycle list has no repeated edge. -/
theorem nodup_edgesOf_cycle {l : List V} (hl : l.Nodup) (h3 : 3 ≤ l.length) :
    (edgesOf (l ++ l.take 1)).Nodup := by
  match l, hl, h3 with
  | h :: t₀ :: t, hl, h3 =>
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, edgesOf_cons_cons]
    have hnd : (t₀ :: t ++ [h]).Nodup := by
      have h' := List.nodup_cons.mp hl
      rw [List.nodup_append]
      refine ⟨h'.2, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact h'.1 ha
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, by simpa using nodup_edgesOf hnd⟩
    have hh : h ∉ t₀ :: t := (List.nodup_cons.mp hl).1
    have := eq_of_mem_edgesOf_concat (List.cons_ne_nil t₀ t) hh _ hmem (Sym2.mem_mk_left h t₀)
    have hlast : (t₀ :: t).getLast (List.cons_ne_nil t₀ t) = t₀ := by
      rcases Sym2.eq_iff.mp this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (h1 ▸ List.getLast_mem _) hh
      · exact h2.symm
    have hnd' := (List.nodup_cons.mp hl).2
    cases t with
    | nil => simp at h3
    | cons t₁ t =>
      rw [List.getLast_cons_cons] at hlast
      exact (List.nodup_cons.mp hnd').1 (hlast ▸ List.getLast_mem _)

/-! ### From lists to walks -/

/-- The edges of any walk are the consecutive pairs of its vertex list. -/
theorem edges_eq_edgesOf {G : SimpleGraph V} {u v : V} :
    ∀ p : G.Walk u v, p.edges = edgesOf p.support
  | .nil => rfl
  | .cons _ p => by
    rw [Walk.edges_cons, Walk.support_cons, edges_eq_edgesOf p]
    cases p with
    | nil => rfl
    | cons _ q => rfl

theorem edges_ofSupport {G : SimpleGraph V} (l : List V) (hne : l ≠ [])
    (hc : l.IsChain G.Adj) : (Walk.ofSupport l hne hc).edges = edgesOf l := by
  rw [edges_eq_edgesOf, Walk.support_ofSupport]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An open piece as a `GPath`. -/
def toGPath (l : List V) (h : IsPiece G (l, false)) : GPath G :=
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by have := h.2.2; omega)
  ⟨l.head hne, l.getLast hne, Walk.ofSupport l hne h.2.1, by
    rw [Walk.isPath_def, Walk.support_ofSupport]; exact h.1⟩

theorem toGPath_edges (l : List V) (h : IsPiece G (l, false)) :
    (toGPath l h).walk.edges = edgesOf l := edges_ofSupport _ _ _

theorem toGPath_s (l : List V) (h : IsPiece G (l, false)) : l.head? = some (toGPath l h).s := by
  cases l with
  | nil => exact absurd h.2.2 (by simp)
  | cons a t => rfl

theorem toGPath_t (l : List V) (h : IsPiece G (l, false)) :
    l.getLast? = some (toGPath l h).t :=
  List.getLast?_eq_some_getLast _

/-- A closed piece as a `GCycle`. -/
def toGCycle (l : List V) (h' : IsPiece G (l, true)) : GCycle G :=
  have h : l.Nodup ∧ (l ++ l.take 1).IsChain G.Adj ∧ 3 ≤ l.length := h'
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by have := h.2.2; omega)
  have hm : l ++ l.take 1 ≠ [] := by simp [hl]
  have hend : (l ++ l.take 1).getLast hm = (l ++ l.take 1).head hm := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a t => simp
  ⟨(l ++ l.take 1).head hm, (Walk.ofSupport _ hm h.2.1).copy rfl hend, by
    rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_copy, Walk.support_copy, edges_ofSupport,
      Walk.support_ofSupport]
    refine ⟨nodup_edgesOf_cycle h.1 h.2.2, fun hnil ↦ ?_, ?_⟩
    · have := congrArg Walk.length hnil
      rw [Walk.length_nil, Walk.length_copy, ← Walk.length_edges, edges_ofSupport,
        length_edgesOf, List.length_append] at this
      have := h.2.2
      omega
    · cases l with
      | nil => exact absurd rfl hl
      | cons a t =>
        simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.tail_cons]
        have h1 := List.nodup_cons.mp h.1
        rw [List.nodup_append]
        refine ⟨h1.2, by simp, ?_⟩
        intro b hb c hc hbc
        rw [List.mem_singleton] at hc
        subst hc hbc
        exact h1.1 hb⟩

theorem toGCycle_edges (l : List V) (h : IsPiece G (l, true)) :
    (toGCycle l h).walk.edges = edgesOf (l ++ l.take 1) := by
  simp [toGCycle, edges_ofSupport]

/-- A piece as a path or a cycle. -/
def toSum : (p : List V × Bool) → IsPiece G p → GPath G ⊕ GCycle G
  | (l, false), h => .inl (toGPath l h)
  | (l, true), h => .inr (toGCycle l h)

/-- Edges of a path or a cycle. -/
def sumEdges : GPath G ⊕ GCycle G → List (Sym2 V)
  | .inl P => P.walk.edges
  | .inr C => C.walk.edges

theorem sumEdges_toSum : ∀ (p : List V × Bool) (h : IsPiece G p),
    sumEdges (toSum p h) = pieceEdges p
  | (l, false), h => toGPath_edges l h
  | (l, true), h => toGCycle_edges l h

theorem perm_sum_flatMap {α β γ : Type*} (f : α → List γ) (g : β → List γ) :
    ∀ S : List (α ⊕ β), List.Perm ((S.filterMap Sum.getLeft?).flatMap f ++
      (S.filterMap Sum.getRight?).flatMap g) (S.flatMap (Sum.elim f g))
  | [] => by simp
  | .inl a :: S => by
    simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.flatMap_cons,
      Sum.elim_inl, List.append_assoc]
    exact (perm_sum_flatMap f g S).append_left (f a)
  | .inr b :: S => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.flatMap_cons,
      Sum.elim_inr]
    exact (List.perm_append_comm_assoc _ _ _).trans ((perm_sum_flatMap f g S).append_left (g b))

theorem length_sum_filterMap {α β : Type*} :
    ∀ S : List (α ⊕ β), (S.filterMap Sum.getLeft?).length + (S.filterMap Sum.getRight?).length =
      S.length
  | [] => rfl
  | .inl a :: S => by
    simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.length_cons,
      ← length_sum_filterMap S]
    omega
  | .inr b :: S => by
    simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.length_cons,
      ← length_sum_filterMap S]
    omega

/-- A decomposition into list pieces. -/
structure LDecomp (G : SimpleGraph V) where
  /-- the pieces -/
  pieces : List (List V × Bool)
  valid : ∀ p ∈ pieces, IsPiece G p
  nodup : (pieces.flatMap pieceEdges).Nodup
  covers : ∀ e ∈ G.edgeSet, ∃ p ∈ pieces, e ∈ pieceEdges p

namespace LDecomp

variable (L : LDecomp G)

/-- The pieces as paths and cycles. -/
def sums : List (GPath G ⊕ GCycle G) := L.pieces.attach.map fun p ↦ toSum p.1 (L.valid p.1 p.2)

theorem flatMap_sums : L.sums.flatMap sumEdges = L.pieces.flatMap pieceEdges := by
  simp only [sums, List.flatMap_map, sumEdges_toSum]
  have : L.pieces.attach.flatMap (fun p ↦ pieceEdges p.1) =
      (L.pieces.attach.map Subtype.val).flatMap pieceEdges := by rw [List.flatMap_map]
  rw [this, List.attach_map_subtype_val]

/-- The corresponding `PCDecomposition`. -/
def toPC : PCDecomposition G where
  paths := L.sums.filterMap Sum.getLeft?
  cycles := L.sums.filterMap Sum.getRight?
  nodup := by
    have hp := perm_sum_flatMap (fun P : GPath G ↦ P.walk.edges)
      (fun C : GCycle G ↦ C.walk.edges) L.sums
    refine hp.nodup_iff.mpr ?_
    have : L.sums.flatMap (Sum.elim (fun P : GPath G ↦ P.walk.edges)
        (fun C : GCycle G ↦ C.walk.edges)) = L.sums.flatMap sumEdges := by
      congr 1; ext1 s; cases s <;> rfl
    rw [this, flatMap_sums]
    exact L.nodup
  covers e he := by
    obtain ⟨p, hp, hep⟩ := L.covers e he
    have hs : toSum p (L.valid p hp) ∈ L.sums :=
      List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
    rw [← sumEdges_toSum p (L.valid p hp)] at hep
    generalize toSum p (L.valid p hp) = s at hs hep
    cases s with
    | inl P => exact Or.inl ⟨P, List.mem_filterMap.mpr ⟨_, hs, rfl⟩, hep⟩
    | inr C => exact Or.inr ⟨C, List.mem_filterMap.mpr ⟨_, hs, rfl⟩, hep⟩

theorem size_toPC : L.toPC.size = L.pieces.length := by
  simp only [PCDecomposition.size, toPC]
  rw [length_sum_filterMap, sums, List.length_map, List.length_attach]

/-- **A list decomposition bounds `pcNumber`.** -/
theorem pcNumber_le : pcNumber G ≤ L.pieces.length :=
  L.size_toPC ▸ Gallai.pcNumber_le L.toPC

/-- An odd vertex is an end of some open piece. -/
theorem exists_end_of_odd {a : V} (ha : Odd (G.degree a)) :
    ∃ l, (l, false) ∈ L.pieces ∧ (l.head? = some a ∨ l.getLast? = some a) := by
  obtain ⟨P, hP, -, hend⟩ := L.toPC.exists_end_of_odd ha
  obtain ⟨s, hs, hsP⟩ := List.mem_filterMap.mp hP
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hs
  match p, hp, hsP with
  | (l, false), hp, hsP =>
    simp only [toSum, Sum.getLeft?_inl, Option.some.injEq] at hsP
    subst hsP
    refine ⟨l, hp, ?_⟩
    rcases hend with rfl | rfl
    · exact Or.inl (toGPath_s l _)
    · exact Or.inr (toGPath_t l _)
  | (l, true), hp, hsP => simp [toSum] at hsP

end LDecomp

end Gallai
