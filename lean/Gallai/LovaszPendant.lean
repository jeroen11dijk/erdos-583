import Gallai.LovaszPivot
import Gallai.Transitions

/-!
# Lovász, case A helpers: a pendant edge, and back from `Option V`

Case A of Lovász's proof (no even non-isolated vertex) needs a new vertex. We hang a pendant
`none — some z` on the graph on `Option V`, run the rerouting step, and then:
* `LDecomp.dropPendant`: remove the pendant edge again. The pendant vertex has one neighbour,
  so it can only sit at an end of a path. Removing it shortens that path or deletes it.
* `LDecomp.ofMapSome`: move a decomposition of `G.map some` back to `G`.

(This replaces the paper's subdivide-then-contract: easier to formalise, same graph `G'`.)
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {W : Type*} [DecidableEq W]

/-! ### List facts -/

theorem exists_edge_of_mem : ∀ {l : List W}, 2 ≤ l.length → ∀ v ∈ l, ∃ e ∈ edgesOf l, v ∈ e
  | a :: b :: t, _, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨s(v, b), by simp, Sym2.mem_mk_left _ _⟩
    · cases t with
      | nil =>
        rw [List.mem_singleton] at hv
        subst hv
        exact ⟨s(a, v), by simp, Sym2.mem_mk_right _ _⟩
      | cons c t =>
        obtain ⟨e, he, hve⟩ := exists_edge_of_mem (l := b :: c :: t) (by simp) v hv
        exact ⟨e, by rw [edgesOf_cons_cons]; exact List.mem_cons_of_mem _ he, hve⟩

theorem isChain_deleteEdges {H : SimpleGraph W} {S : Set (Sym2 W)} :
    ∀ {l : List W}, l.IsChain H.Adj → (∀ e ∈ edgesOf l, e ∉ S) →
      l.IsChain (H.deleteEdges S).Adj
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: t, hc, hS => by
    rw [List.isChain_cons_cons] at hc ⊢
    refine ⟨(deleteEdges_adj).mpr ⟨hc.1, hS _ (by simp)⟩, isChain_deleteEdges hc.2 ?_⟩
    intro e he
    exact hS e (by rw [edgesOf_cons_cons]; exact List.mem_cons_of_mem _ he)

theorem IsPiece.deleteEdges {H : SimpleGraph W} {S : Set (Sym2 W)} :
    ∀ {q : List W × Bool}, IsPiece H q → (∀ e ∈ pieceEdges q, e ∉ S) →
      IsPiece (H.deleteEdges S) q
  | (_, false), ⟨h₁, h₂, h₃⟩, hS => ⟨h₁, isChain_deleteEdges h₂ hS, h₃⟩
  | (_, true), ⟨h₁, h₂, h₃⟩, hS => ⟨h₁, isChain_deleteEdges h₂ hS, h₃⟩

theorem flatMap_sublist {α β : Type*} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, List.Sublist (f a) (g a)) →
      List.Sublist (l.flatMap f) (l.flatMap g)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (flatMap_sublist fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

theorem flatMap_filter_sublist {α β : Type*} (f : α → List β) (p : α → Bool) :
    ∀ l : List α, List.Sublist ((l.filter p).flatMap f) (l.flatMap f)
  | [] => List.Sublist.slnil
  | a :: l => by
    rw [List.filter_cons]
    split_ifs
    · simp only [List.flatMap_cons]
      exact (flatMap_filter_sublist f p l).append_left _
    · simp only [List.flatMap_cons]
      exact (flatMap_filter_sublist f p l).trans (List.sublist_append_right _ _)

/-! ### Dropping a pendant edge -/

variable [Fintype W]

/-- A vertex `w` with one neighbour `z` sits only at an end of a path piece. -/
theorem LDecomp.pendant_end {H : SimpleGraph W} [DecidableRel H.Adj] {w z : W}
    (hnb : ∀ u, H.Adj w u ↔ u = z) (L : LDecomp H) {q : List W × Bool} (hq : q ∈ L.pieces)
    (hw : w ∈ q.1) : q.2 = false ∧ (q.1.head? = some w ∨ q.1.getLast? = some w) := by
  have hedge : ∀ e ∈ H.edgeSet, w ∈ e → e = s(w, z) := by
    intro e he hwe
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · rw [(hnb b).mp he]
      · rw [(hnb a).mp he.symm, Sym2.eq_swap]
  obtain ⟨l, b⟩ := q
  cases b
  · refine ⟨rfl, ?_⟩
    let P := toGPath l (L.valid _ hq)
    have hsupp : P.walk.support = l := Walk.support_ofSupport _ _
    by_contra hne
    push Not at hne
    have hs : w ≠ P.s := fun h ↦ hne.1 (by rw [toGPath_s l (L.valid _ hq)]; exact congrArg some h.symm)
    have ht : w ≠ P.t := fun h ↦ hne.2 (by rw [toGPath_t l (L.valid _ hq)]; exact congrArg some h.symm)
    obtain ⟨e₁, h₁, e₂, h₂, hne', hw₁, hw₂⟩ :=
      P.isPath.two_edges_inner (by rw [hsupp]; exact hw) hs ht
    exact hne' ((hedge e₁ (P.walk.edges_subset_edgeSet h₁) hw₁).trans
      (hedge e₂ (P.walk.edges_subset_edgeSet h₂) hw₂).symm)
  · exfalso
    let C := toGCycle l (L.valid _ hq)
    have hsupp : w ∈ C.walk.support := by
      simp only [C, toGCycle, Walk.support_copy, Walk.support_ofSupport]
      exact List.mem_append_left _ hw
    obtain ⟨e₁, e₂, h₁, h₂, hne', hw₁, hw₂⟩ := C.isCycle.exists_two_edges hsupp
    exact hne' ((hedge e₁ (C.walk.edges_subset_edgeSet h₁) hw₁).trans
      (hedge e₂ (C.walk.edges_subset_edgeSet h₂) hw₂).symm)

/-- **Drop a pendant edge.** -/
theorem LDecomp.dropPendant {H : SimpleGraph W} [DecidableRel H.Adj] {w z : W}
    (hnb : ∀ u, H.Adj w u ↔ u = z) (L : LDecomp H) :
    ∃ L' : LDecomp (H.deleteEdges {s(w, z)}), L'.pieces.length ≤ L.pieces.length ∧
      ∀ q' ∈ L'.pieces, ∃ q ∈ L.pieces, q'.2 = q.2 := by
  classical
  let trim : List W × Bool → List W × Bool := fun q ↦ (q.1.filter fun v ↦ v ≠ w, q.2)
  -- what trimming does to one piece
  have key : ∀ q ∈ L.pieces, List.Sublist (pieceEdges (trim q)) (pieceEdges q) ∧
      (∀ e ∈ pieceEdges q, w ∉ e → e ∈ pieceEdges (trim q)) ∧
      (∀ e ∈ pieceEdges (trim q), w ∉ e) ∧
      (2 ≤ (trim q).1.length → IsPiece H (trim q)) := by
    intro q hq
    have hv := L.valid q hq
    by_cases hw : w ∈ q.1
    · obtain ⟨hb, hend⟩ := L.pendant_end hnb hq hw
      obtain ⟨l, b⟩ := q
      simp only at hb hend hw
      subst hb
      obtain ⟨hnd, hch, hlen⟩ := hv
      rcases hend with hh | hl
      · obtain ⟨t, rfl⟩ : ∃ t, l = w :: t := by
          cases l with
          | nil => simp at hh
          | cons a t => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨t, hh ▸ rfl⟩
        have hwt : w ∉ t := (List.nodup_cons.mp hnd).1
        have htr : trim (w :: t, false) = (t, false) := by
          simp only [trim, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, if_false]
          rw [List.filter_eq_self.mpr]
          intro v hv; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hwt hv
        rw [htr]
        refine ⟨?_, ?_, ?_, ?_⟩
        · show List.Sublist (edgesOf t) (edgesOf (w :: t))
          rw [edgesOf_cons]; exact List.sublist_append_right _ _
        · intro e he hwe
          show e ∈ edgesOf t
          have he' : e ∈ edgesOf (w :: t) := he
          rw [edgesOf_cons, List.mem_append] at he'
          rcases he' with he' | he'
          · cases t <;> simp_all
          · exact he'
        · intro e he hwe
          exact hwt (mem_of_mem_edgesOf he w hwe)
        · intro h2
          exact ⟨(List.nodup_cons.mp hnd).2, hch.tail, h2⟩
      · obtain ⟨t, rfl⟩ : ∃ t, l = t ++ [w] := by
          have hl' : l ≠ [] := by rintro rfl; simp at hl
          refine ⟨l.dropLast, ?_⟩
          conv_lhs => rw [← List.dropLast_append_getLast hl']
          rw [List.getLast?_eq_some_getLast hl', Option.some.injEq] at hl
          rw [hl]
        have hwt : w ∉ t := fun h ↦ by
          rw [List.nodup_append] at hnd
          exact hnd.2.2 w h w (by simp) rfl
        have htr : trim (t ++ [w], false) = (t, false) := by
          simp only [trim, List.filter_append, List.filter_cons, ne_eq, not_true_eq_false,
            decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
          rw [List.filter_eq_self.mpr]
          intro v hv; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hwt hv
        rw [htr]
        refine ⟨?_, ?_, ?_, ?_⟩
        · show List.Sublist (edgesOf t) (edgesOf (t ++ [w]))
          rw [edgesOf_concat]; exact List.sublist_append_left _ _
        · intro e he hwe
          show e ∈ edgesOf t
          have he' : e ∈ edgesOf (t ++ [w]) := he
          rw [edgesOf_concat, List.mem_append] at he'
          rcases he' with he' | he'
          · exact he'
          · cases h : t.getLast? <;> simp_all
        · intro e he hwe
          exact hwt (mem_of_mem_edgesOf he w hwe)
        · intro h2
          exact ⟨(List.nodup_append.mp hnd).1, hch.left_of_append, h2⟩
    · have htr : trim q = q := by
        obtain ⟨l, b⟩ := q
        simp only [trim, Prod.mk.injEq, and_true]
        rw [List.filter_eq_self.mpr]
        intro v hv; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hw hv
      rw [htr]
      refine ⟨List.Sublist.refl _, fun e he _ ↦ he, fun e he hwe ↦ ?_, fun _ ↦ hv⟩
      obtain ⟨l, b⟩ := q
      cases b
      · exact hw (mem_of_mem_edgesOf he w hwe)
      · have := mem_of_mem_edgesOf he w hwe
        rw [List.mem_append] at this
        rcases this with h | h
        · exact hw h
        · exact hw (List.mem_of_mem_take h)
  let pieces' := (L.pieces.map trim).filter fun q ↦ 2 ≤ q.1.length
  have hnotS : ∀ q ∈ pieces', ∀ e ∈ pieceEdges q, e ∉ ({s(w, z)} : Set (Sym2 W)) := by
    intro q hq e he hS
    obtain ⟨hq', -⟩ := List.mem_filter.mp hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'
    rw [Set.mem_singleton_iff] at hS
    exact (key q₀ hq₀).2.2.1 e he (hS ▸ Sym2.mem_mk_left w z)
  refine ⟨⟨pieces', ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    have hq2 := (List.mem_filter.mp hq)
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq2.1
    exact ((key q₀ hq₀).2.2.2 (by simpa using hq2.2)).deleteEdges (hnotS _ hq)
  · refine List.Sublist.nodup ?_ L.nodup
    refine (flatMap_filter_sublist _ _ _).trans ?_
    rw [List.flatMap_map]
    exact flatMap_sublist fun q hq ↦ (key q hq).1
  · intro e he
    rw [edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff] at he
    have hwe : w ∉ e := fun hwe ↦ by
      apply he.2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := he.1
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · rw [(hnb b).mp hab]
        · rw [(hnb a).mp hab.symm, Sym2.eq_swap]
    obtain ⟨q, hq, heq⟩ := L.covers e he.1
    have het := (key q hq).2.1 e heq hwe
    refine ⟨trim q, List.mem_filter.mpr ⟨List.mem_map_of_mem hq, ?_⟩, het⟩
    -- a piece with an edge has at least two vertices
    obtain ⟨l, b⟩ := q
    cases b
    · have h1 := length_edgesOf l
      have h2 : (pieceEdges (trim (l, false))).length ≠ 0 := by
        intro h0; rw [List.length_eq_zero_iff] at h0; rw [h0] at het; simp at het
      have h3 := length_edgesOf (trim (l, false)).1
      have h4 : pieceEdges (trim (l, false)) = edgesOf (trim (l, false)).1 := rfl
      rw [h4] at h2
      simp only [decide_eq_true_eq]
      omega
    · by_cases hw : w ∈ l
      · exact absurd (L.pendant_end hnb hq hw).1 (by simp)
      · have htr : (trim (l, true)).1 = l := by
          simp only [trim]
          rw [List.filter_eq_self.mpr]
          intro v hv; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hw hv
        have := (L.valid _ hq).2.2
        exact decide_eq_true (by rw [htr]; omega)
  · simp only [pieces']
    exact (List.length_filter_le _ _).trans (by simp)
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact ⟨q₀, hq₀, rfl⟩

/-! ### Back from `Option V` -/

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgesOf_map {α β : Type*} (g : α → β) :
    ∀ l : List α, edgesOf (l.map g) = (edgesOf l).map (Sym2.map g)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    show s(g a, g b) :: edgesOf ((b :: t).map g) = Sym2.map g s(a, b) :: _
    rw [edgesOf_map g (b :: t)]
    rfl

theorem pieceEdges_map {α β : Type*} (g : α → β) (l : List α) (b : Bool) :
    pieceEdges (l.map g, b) = (pieceEdges (l, b)).map (Sym2.map g) := by
  cases b
  · exact edgesOf_map g l
  · show edgesOf (l.map g ++ (l.map g).take 1) = _
    rw [← List.map_take, ← List.map_append]
    exact edgesOf_map g _

theorem map_filterMap_id {l : List (Option V)} (h : none ∉ l) : (l.filterMap id).map some = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | none => simp at h
    | some a =>
      show some a :: (t.filterMap id).map some = some a :: t
      rw [ih (fun h' ↦ h (List.mem_cons_of_mem _ h'))]

/-- A decomposition of `G.map some` (on `Option V`) gives one of `G`. -/
theorem LDecomp.ofMapSome {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : LDecomp (G.map (Function.Embedding.some : V ↪ Option V))) :
    ∃ L' : LDecomp G, L'.pieces.length = L.pieces.length ∧
      ∀ q' ∈ L'.pieces, ∃ q ∈ L.pieces, q'.2 = q.2 := by
  classical
  have hnone : ∀ q ∈ L.pieces, none ∉ q.1 := by
    intro q hq hn
    have h2 : 2 ≤ q.1.length := by
      obtain ⟨l, b⟩ := q
      cases b
      · exact (L.valid _ hq).2.2
      · have : 3 ≤ l.length := (L.valid _ hq).2.2
        show 2 ≤ l.length
        omega
    obtain ⟨e, he, hne⟩ := exists_edge_of_mem h2 none hn
    have hpe : e ∈ pieceEdges q := by
      obtain ⟨l, b⟩ := q
      cases b
      · exact he
      · show e ∈ edgesOf (l ++ l.take 1)
        cases hl : l with
        | nil => rw [hl] at he; simp at he
        | cons a t =>
          rw [hl] at he
          simp only [List.take_succ_cons, List.take_zero]
          rw [edgesOf_concat]
          exact List.mem_append_left _ he
    have heH := pieceEdges_subset (L.valid q hq) e hpe
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨u, v, -, rfl, rfl⟩ := (map_adj _ G a b).mp heH
      simp at hne
  let back : List (Option V) × Bool → List V × Bool := fun q ↦ (q.1.filterMap id, q.2)
  have hback : ∀ q ∈ L.pieces, q = ((back q).1.map some, (back q).2) := by
    intro q hq
    simp only [back]
    rw [map_filterMap_id (hnone q hq)]
  have hedges : ∀ q ∈ L.pieces, pieceEdges q = (pieceEdges (back q)).map (Sym2.map some) := by
    intro q hq
    conv_lhs => rw [hback q hq]
    exact pieceEdges_map some _ _
  refine ⟨⟨L.pieces.map back, ?_, ?_, ?_⟩, by simp, fun q' hq' ↦ ?_⟩
  rotate_left 3
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact ⟨q, hq, rfl⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have hv := L.valid q hq
    rw [hback q hq] at hv
    generalize back q = q' at hv ⊢
    obtain ⟨l, b⟩ := q'
    have hadj : ∀ a b : V,
        (G.map (Function.Embedding.some : V ↪ Option V)).Adj (some a) (some b) → G.Adj a b :=
      fun a b h ↦ map_adj_apply.mp h
    cases b
    · obtain ⟨h₁, h₂, h₃⟩ := hv
      refine ⟨h₁.of_map _, ?_, by simpa using h₃⟩
      exact (List.isChain_map some).mp h₂ |>.imp fun a b h ↦ hadj a b h
    · obtain ⟨h₁, h₂, h₃⟩ := hv
      refine ⟨h₁.of_map _, ?_, by simpa using h₃⟩
      rw [← List.map_take, ← List.map_append] at h₂
      exact (List.isChain_map some).mp h₂ |>.imp fun a b h ↦ hadj a b h
  · apply List.Nodup.of_map (Sym2.map some)
    have : L.pieces.flatMap pieceEdges =
        ((L.pieces.map back).flatMap pieceEdges).map (Sym2.map some) := by
      rw [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun q hq ↦ hedges q hq
    rw [← this]
    exact L.nodup
  · intro e he
    have he' : Sym2.map some e ∈ (G.map (Function.Embedding.some : V ↪ Option V)).edgeSet := by
      induction e using Sym2.ind with
      | _ a b =>
        show (G.map (Function.Embedding.some : V ↪ Option V)).Adj
          (Function.Embedding.some a) (Function.Embedding.some b)
        exact map_adj_apply.mpr he
    obtain ⟨q, hq, heq⟩ := L.covers _ he'
    rw [hedges q hq, List.mem_map] at heq
    obtain ⟨e', he', hee⟩ := heq
    rw [Sym2.map.injective (Option.some_injective V) hee] at he'
    exact ⟨back q, List.mem_map_of_mem hq, he'⟩

end Gallai
