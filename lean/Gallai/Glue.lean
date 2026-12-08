import Gallai.Converse

/-!
# Gluing at a cut vertex

Let `G = B ⊔ R`, where `B` and `R` only meet at the vertex `v`: no vertex other than `v` has
edges in both (`Sep B R v`). Then `v` is a cut vertex (or `B` or `R` is empty), and the path
number of `G` is determined by `B` and `R` alone:

* every cycle of `G` lies in `B` or in `R` (`isCycle_oneSide`);
* pairings of `B` and `R` with two breaks on every cycle combine into one of `G`, also pairing
  `k ≤ min(t_B, t_R)` unpaired `B`-edges at `v` with unpaired `R`-edges there
  (`exists_glue`);
* a pairing of `G` with two breaks on every cycle restricts to such pairings of `B` and `R`
  (`exists_split`).

With `t_B`, `t_R` the numbers of unpaired edges at `v`, the unpaired ends of `G` number
`free(B) + free(R) − 2 min(t_B, t_R)` at best (`pathNumber_glue`). In terms of paths, a
`B`-path and an `R`-path that both end at `v` join into one path, and nothing else joins.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` and `R` share no vertex other than `v`: a vertex `x ≠ v` with a `B`-edge has no
`R`-edge. -/
def Sep (B R : SimpleGraph V) (v : V) : Prop := ∀ ⦃x y z : V⦄, x ≠ v → B.Adj x y → ¬ R.Adj x z

namespace Sep

variable {B R : SimpleGraph V} {v : V} (hS : Sep B R v)
include hS

/-- A `B`-edge and an `R`-edge can only meet at `v`. -/
theorem eq_of_mem {e f : Sym2 V} (he : e ∈ B.edgeSet) (hf : f ∈ R.edgeSet) {x : V}
    (hxe : x ∈ e) (hxf : x ∈ f) : x = v := by
  by_contra hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
  exact hS hx he hf

/-- No edge is in both. -/
theorem not_mem_right {e : Sym2 V} (he : e ∈ B.edgeSet) : e ∉ R.edgeSet := by
  intro hf
  induction e using Sym2.ind with
  | _ x y =>
    have hx := hS.eq_of_mem he hf (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x y)
    have hy := hS.eq_of_mem he hf (Sym2.mem_mk_right x y) (Sym2.mem_mk_right x y)
    exact B.ne_of_adj he (hx.trans hy.symm)

/-- Two edges of `B ⊔ R` meeting at a vertex other than `v` lie on the same side. -/
theorem mem_left_iff {e f : Sym2 V} (he : e ∈ (B ⊔ R).edgeSet) (hf : f ∈ (B ⊔ R).edgeSet)
    {x : V} (hxe : x ∈ e) (hxf : x ∈ f) (hx : x ≠ v) : e ∈ B.edgeSet ↔ f ∈ B.edgeSet := by
  rw [edgeSet_sup] at he hf
  rcases he with he | he <;> rcases hf with hf | hf
  · exact iff_of_true he hf
  · exact absurd (hS.eq_of_mem he hf hxe hxf) hx
  · exact absurd (hS.eq_of_mem hf he hxf hxe) hx
  · exact iff_of_false (fun h ↦ hS.not_mem_right h he) (fun h ↦ hS.not_mem_right h hf)

/-- All edges of a path whose inner vertices avoid `v` lie on the side of any edge `e` at its
start `x ≠ v`. -/
theorem path_side {x y : V} (p : (B ⊔ R).Walk x y) (hp : p.IsPath)
    (hint : ∀ w ∈ p.support, w ≠ x → w ≠ y → w ≠ v) {e : Sym2 V} (he : e ∈ (B ⊔ R).edgeSet)
    (hxe : x ∈ e) (hx : x ≠ v) : ∀ f ∈ p.edges, (f ∈ B.edgeSet ↔ e ∈ B.edgeSet) := by
  induction p generalizing e with
  | nil => simp
  | @cons x z y h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    have hf0 : s(x, z) ∈ (B ⊔ R).edgeSet := h
    have h0 : s(x, z) ∈ B.edgeSet ↔ e ∈ B.edgeSet :=
      hS.mem_left_iff hf0 he (Sym2.mem_mk_left x z) hxe hx
    intro f hf
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h0
    by_cases hzy : z = y
    · subst hzy
      have := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp.1)
      subst this
      simp at hf
    have hzx : z ≠ x := (B ⊔ R).ne_of_adj h |>.symm
    have hz : z ≠ v := hint z (by simp) hzx hzy
    have hint' : ∀ w ∈ q.support, w ≠ z → w ≠ y → w ≠ v := by
      intro w hw hwz hwy
      refine hint w (by simp [hw]) ?_ hwy
      rintro rfl
      exact hp.2 hw
    rw [ih hp.1 hint' hf0 (Sym2.mem_mk_right x z) hz f hf, h0]

/-- **Every cycle of `B ⊔ R` lies in `B` or in `R`.** -/
theorem isCycle_oneSide {u : V} {c : (B ⊔ R).Walk u u} (hc : c.IsCycle) :
    (∀ f ∈ c.edges, f ∈ B.edgeSet) ∨ (∀ f ∈ c.edges, f ∈ R.edgeSet) := by
  -- first reduce to a cycle that starts at `v` or avoids `v`
  suffices key : ∀ {u : V} (c : (B ⊔ R).Walk u u), c.IsCycle → (u = v ∨ v ∉ c.support) →
      (∀ f ∈ c.edges, f ∈ B.edgeSet) ∨ (∀ f ∈ c.edges, f ∈ R.edgeSet) by
    by_cases hv : v ∈ c.support
    · have h := key (c.rotate v hv) (hc.rotate hv) (Or.inl rfl)
      have hmem : ∀ f, f ∈ (c.rotate v hv).edges ↔ f ∈ c.edges :=
        fun f ↦ (c.rotate_edges v hv).mem_iff
      simpa only [hmem] using h
    · exact key c hc (Or.inr hv)
  intro u c hc hu
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ x _ h p =>
    rw [Walk.cons_isCycle_iff] at hc
    have hx : x ≠ v := by
      rcases hu with rfl | hu
      · exact (B ⊔ R).ne_of_adj h |>.symm
      · rintro rfl; exact hu (by simp)
    have hint : ∀ w ∈ p.support, w ≠ x → w ≠ u → w ≠ v := by
      intro w hw _ hwu
      rcases hu with rfl | hu
      · exact hwu
      · rintro rfl; exact hu (by simp [hw])
    have he : s(u, x) ∈ (B ⊔ R).edgeSet := h
    have hside := hS.path_side p hc.1 hint he (Sym2.mem_mk_right u x) hx
    have hall : ∀ f ∈ (Walk.cons h p).edges, (f ∈ B.edgeSet ↔ s(u, x) ∈ B.edgeSet) := by
      intro f hf
      rw [Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact Iff.rfl
      · exact hside f hf
    have hsup : ∀ f ∈ (Walk.cons h p).edges, f ∈ B.edgeSet ∨ f ∈ R.edgeSet := fun f hf ↦ by
      rw [← Set.mem_union, ← edgeSet_sup]; exact (Walk.cons h p).edges_subset_edgeSet hf
    by_cases hB : s(u, x) ∈ B.edgeSet
    · exact Or.inl fun f hf ↦ (hall f hf).mpr hB
    · exact Or.inr fun f hf ↦ ((hsup f hf).resolve_left fun h' ↦ hB ((hall f hf).mp h'))

theorem mem_sup {e : Sym2 V} (he : e ∈ (B ⊔ R).edgeSet) : e ∈ B.edgeSet ∨ e ∈ R.edgeSet := by
  rwa [edgeSet_sup] at he

theorem mem_right_iff {e : Sym2 V} (he : e ∈ (B ⊔ R).edgeSet) :
    e ∈ R.edgeSet ↔ e ∉ B.edgeSet :=
  ⟨fun hR hB ↦ hS.not_mem_right hB hR, fun hB ↦ (hS.mem_sup he).resolve_left hB⟩

end Sep

/-! ### Restricting a pairing to a subgraph -/

namespace Transitions

/-- Keep the pairs between edges of `H`. -/
def toSub {G : SimpleGraph V} (T : Transitions G) (H : SimpleGraph V) : Transitions H where
  r x a b := T.r x a b ∧ a ∈ H.edgeSet ∧ b ∈ H.edgeSet
  symm h := ⟨T.symm h.1, h.2.2, h.2.1⟩
  inc h := ⟨h.2.1, (T.inc h.1).2⟩
  ne h := T.ne h.1
  uniq h₁ h₂ := T.uniq h₁.1 h₂.1

theorem TwoBreaks.toSub {G H : SimpleGraph V} {T : Transitions G} (hT : T.TwoBreaks)
    (hH : H ≤ G) : (T.toSub H).TwoBreaks := by
  intro u c hc
  obtain ⟨v₁, h₁, v₂, h₂, hne, hb₁, hb₂⟩ := hT u (c.mapLe hH) ((Walk.isCycle_mapLe _).mpr hc)
  rw [Walk.support_mapLe_eq_support] at h₁ h₂
  refine ⟨v₁, h₁, v₂, h₂, hne, ?_, ?_⟩ <;> rintro ⟨e₁, he₁, e₂, he₂, hne', hv₁, hv₂, hr⟩
  · exact hb₁ ⟨e₁, by rwa [Walk.edges_mapLe_eq_edges], e₂, by rwa [Walk.edges_mapLe_eq_edges],
      hne', hv₁, hv₂, hr.1⟩
  · exact hb₂ ⟨e₁, by rwa [Walk.edges_mapLe_eq_edges], e₂, by rwa [Walk.edges_mapLe_eq_edges],
      hne', hv₁, hv₂, hr.1⟩

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (T : Transitions G)

/-- Where all edges at `x` are on one side of `H`, restricting frees nothing new. -/
theorem freeAt_toSub_eq {x : V}
    (hside : ∀ e ∈ G.incidenceSet x, ∀ f ∈ G.incidenceSet x, e ∈ H.edgeSet → f ∈ H.edgeSet)
    (hH : H ≤ G) :
    (T.toSub H).freeAt x = (T.freeAt x).filter (· ∈ H.edgeSet) := by
  ext f
  rw [mem_filter, mem_freeAt, mem_freeAt]
  constructor
  · rintro ⟨⟨hfH, hxf⟩, hfree⟩
    refine ⟨⟨⟨edgeSet_mono hH hfH, hxf⟩, fun g hg ↦ ?_⟩, hfH⟩
    have hg' := T.inc (T.symm hg)
    exact hfree g ⟨hg, hfH, hside f ⟨edgeSet_mono hH hfH, hxf⟩ g hg' hfH⟩
  · rintro ⟨⟨⟨_, hxf⟩, hfree⟩, hfH⟩
    exact ⟨⟨hfH, hxf⟩, fun g hg ↦ hfree g hg.1⟩

/-- The `H`-edges at `x` paired (by `T`) with an edge outside `H`. -/
noncomputable def cross (H : SimpleGraph V) (x : V) : Finset (Sym2 V) := by
  classical exact
    (G.incidenceFinset x).filter fun f ↦ f ∈ H.edgeSet ∧ ∃ g, T.r x f g ∧ g ∉ H.edgeSet

theorem mem_cross {x : V} {f : Sym2 V} :
    f ∈ T.cross H x ↔ f ∈ G.incidenceSet x ∧ f ∈ H.edgeSet ∧ ∃ g, T.r x f g ∧ g ∉ H.edgeSet := by
  unfold cross
  simp only [mem_filter, mem_incidenceFinset]

/-- Restricting frees exactly the edges paired across. -/
theorem card_freeAt_toSub (hH : H ≤ G) (x : V) :
    #((T.toSub H).freeAt x) = #((T.freeAt x).filter (· ∈ H.edgeSet)) + #(T.cross H x) := by
  classical
  rw [← card_filter_add_card_filter_not (s := (T.toSub H).freeAt x) (fun f ↦ ∀ g, ¬ T.r x f g)]
  congr 2
  · ext f
    simp only [mem_filter, mem_freeAt]
    constructor
    · rintro ⟨⟨⟨hfH, hxf⟩, _⟩, hfree⟩
      exact ⟨⟨⟨edgeSet_mono hH hfH, hxf⟩, hfree⟩, hfH⟩
    · rintro ⟨⟨⟨_, hxf⟩, hfree⟩, hfH⟩
      exact ⟨⟨⟨hfH, hxf⟩, fun g hg ↦ hfree g hg.1⟩, hfree⟩
  · ext f
    simp only [mem_filter, mem_freeAt, mem_cross, not_forall, not_not]
    constructor
    · rintro ⟨⟨⟨hfH, hxf⟩, hfree⟩, g, hg⟩
      refine ⟨⟨edgeSet_mono hH hfH, hxf⟩, hfH, g, hg, fun hgH ↦ hfree g ⟨hg, hfH, hgH⟩⟩
    · rintro ⟨-, hfH, g, hg, hgH⟩
      refine ⟨⟨⟨hfH, (T.inc hg).2⟩, fun g' hg' ↦ ?_⟩, g, hg⟩
      exact hgH (T.uniq hg hg'.1 ▸ hg'.2.2)

end Transitions

namespace Sep

variable {B R : SimpleGraph V} {v : V} (hS : Sep B R v) [DecidableRel B.Adj] [DecidableRel R.Adj]
include hS

/-- At `v`, as many `B`-edges are paired across as `R`-edges. -/
theorem card_cross_le (T : Transitions (B ⊔ R)) :
    #(T.cross B v) ≤ #(T.cross R v) := by
  refine card_le_card_of_forall_subsingleton (r := T.r v) (fun f hf ↦ ?_) (fun g _ ↦ ?_)
  · obtain ⟨hfv, hfB, g, hg, hgB⟩ := (T.mem_cross).mp hf
    have hgv := T.inc (T.symm hg)
    refine ⟨g, (T.mem_cross).mpr ⟨hgv, (hS.mem_right_iff hgv.1).mpr hgB, f, T.symm hg, ?_⟩, hg⟩
    exact fun hfR ↦ hS.not_mem_right hfB hfR
  · intro a ha a' ha'
    exact T.uniq (T.symm ha.2) (T.symm ha'.2)

theorem card_cross_le' (T : Transitions (B ⊔ R)) :
    #(T.cross R v) ≤ #(T.cross B v) := by
  refine card_le_card_of_forall_subsingleton (r := T.r v) (fun f hf ↦ ?_) (fun g _ ↦ ?_)
  · obtain ⟨hfv, hfR, g, hg, hgR⟩ := (T.mem_cross).mp hf
    have hgv := T.inc (T.symm hg)
    have hgB : g ∈ B.edgeSet := (hS.mem_sup hgv.1).resolve_right hgR
    refine ⟨g, (T.mem_cross).mpr ⟨hgv, hgB, f, T.symm hg, ?_⟩, hg⟩
    exact fun hfB ↦ hS.not_mem_right hfB hfR
  · intro a ha a' ha'
    exact T.uniq (T.symm ha.2) (T.symm ha'.2)

/-- The unpaired ends of `T` at `x` split into `B`-edges and `R`-edges. -/
theorem card_filter_add (T : Transitions (B ⊔ R)) (x : V) :
    #((T.freeAt x).filter (· ∈ B.edgeSet)) + #((T.freeAt x).filter (· ∈ R.edgeSet)) =
      #(T.freeAt x) := by
  classical
  rw [← card_filter_add_card_filter_not (s := T.freeAt x) (fun f ↦ f ∈ B.edgeSet)]
  congr 2
  refine filter_congr fun f hf ↦ ?_
  exact hS.mem_right_iff ((T.mem_freeAt).mp hf).1.1

/-- **Splitting.** A pairing of `B ⊔ R` with two breaks on every cycle restricts to such
pairings of `B` and `R`, whose unpaired ends exceed those of `T` by at most
`2 min(t_B, t_R)`. -/
theorem exists_split (T : Transitions (B ⊔ R)) (hT : T.TwoBreaks) :
    ∃ TB : Transitions B, ∃ TR : Transitions R, TB.TwoBreaks ∧ TR.TwoBreaks ∧
      TB.freeCount + TR.freeCount ≤ T.freeCount + 2 * min #(TB.freeAt v) #(TR.freeAt v) := by
  refine ⟨T.toSub B, T.toSub R, hT.toSub le_sup_left, hT.toSub le_sup_right, ?_⟩
  have hoff : ∀ x, x ≠ v →
      #((T.toSub B).freeAt x) + #((T.toSub R).freeAt x) = #(T.freeAt x) := by
    intro x hx
    rw [← hS.card_filter_add T x]
    congr 2
    · refine T.freeAt_toSub_eq (fun e he f hf heB ↦ ?_) le_sup_left
      exact (hS.mem_left_iff he.1 hf.1 he.2 hf.2 hx).mp heB
    · refine T.freeAt_toSub_eq (fun e he f hf heR ↦ ?_) le_sup_right
      rw [hS.mem_right_iff he.1] at heR
      rw [hS.mem_right_iff hf.1]
      exact fun hfB ↦ heR ((hS.mem_left_iff he.1 hf.1 he.2 hf.2 hx).mpr hfB)
  have hv : #((T.toSub B).freeAt v) + #((T.toSub R).freeAt v) ≤
      #(T.freeAt v) + 2 * min #((T.toSub B).freeAt v) #((T.toSub R).freeAt v) := by
    have h1 := T.card_freeAt_toSub le_sup_left v
    have h2 := T.card_freeAt_toSub le_sup_right v
    have h3 := hS.card_filter_add T v
    have h4 := hS.card_cross_le T
    have h5 := hS.card_cross_le' T
    omega
  unfold Transitions.freeCount
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v),
    ← add_sum_erase _ _ (mem_univ v)]
  have : ∑ x ∈ univ.erase v, #((T.toSub B).freeAt x) + ∑ x ∈ univ.erase v, #((T.toSub R).freeAt x)
      = ∑ x ∈ univ.erase v, #(T.freeAt x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx ↦ hoff x (ne_of_mem_erase hx)
  omega

end Sep

/-! ### Gluing two pairings -/

namespace Glue

variable {B R : SimpleGraph V} (v : V) [DecidableRel B.Adj] [DecidableRel R.Adj]

/-- The `i`-th unpaired `B`-edge at `v` is matched with the `i`-th unpaired `R`-edge. -/
def Matched (LB LR : List (Sym2 V)) (e f : Sym2 V) : Prop :=
  ∃ i, ∃ (h₁ : i < LB.length) (h₂ : i < LR.length), e = LB[i] ∧ f = LR[i]

variable (TB : Transitions B) (TR : Transitions R)

/-- The unpaired `B`-edges at `v`, in some order. -/
noncomputable abbrev LB : List (Sym2 V) := (TB.freeAt v).toList
/-- The unpaired `R`-edges at `v`, in some order. -/
noncomputable abbrev LR : List (Sym2 V) := (TR.freeAt v).toList

theorem lb_mem {i : ℕ} (h : i < (LB v TB).length) : (LB v TB)[i] ∈ TB.freeAt v :=
  mem_toList.mp (List.getElem_mem h)

theorem lr_mem {i : ℕ} (h : i < (LR v TR).length) : (LR v TR)[i] ∈ TR.freeAt v :=
  mem_toList.mp (List.getElem_mem h)

/-- The pairs of `TB` and `TR`, and the matched pairs at `v`. -/
def glueR (x : V) (e f : Sym2 V) : Prop :=
  TB.r x e f ∨ TR.r x e f ∨
    (x = v ∧ (Matched (LB v TB) (LR v TR) e f ∨
      Matched (LB v TB) (LR v TR) f e))

theorem matched_left {e f : Sym2 V} (h : Matched (LB v TB) (LR v TR) e f) :
    e ∈ TB.freeAt v ∧ f ∈ TR.freeAt v := by
  obtain ⟨i, h₁, h₂, rfl, rfl⟩ := h
  exact ⟨lb_mem v TB h₁, lr_mem v TR h₂⟩

theorem glueR_symm {x : V} {e f : Sym2 V} (h : glueR v TB TR x e f) : glueR v TB TR x f e := by
  rcases h with h | h | ⟨hx, h | h⟩
  · exact Or.inl (TB.symm h)
  · exact Or.inr (Or.inl (TR.symm h))
  · exact Or.inr (Or.inr ⟨hx, Or.inr h⟩)
  · exact Or.inr (Or.inr ⟨hx, Or.inl h⟩)

/-- Every pair of the glued system is between two `B`-edges, two `R`-edges, or a `B`-edge and an
`R`-edge at `v`; in the first two cases it is a pair of `TB` or `TR`. -/
theorem glueR_cases {x : V} {e f : Sym2 V} (h : glueR v TB TR x e f) :
    TB.r x e f ∨ TR.r x e f ∨ (x = v ∧ ((e ∈ TB.freeAt v ∧ f ∈ TR.freeAt v) ∨
      (e ∈ TR.freeAt v ∧ f ∈ TB.freeAt v))) := by
  rcases h with h | h | ⟨hx, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hx, Or.inl (matched_left v TB TR h)⟩)
  · exact Or.inr (Or.inr ⟨hx, Or.inr (matched_left v TB TR h).symm⟩)

theorem mem_B_of_free {e : Sym2 V} (h : e ∈ TB.freeAt v) : e ∈ B.edgeSet :=
  ((TB.mem_freeAt).mp h).1.1

theorem mem_R_of_free {e : Sym2 V} (h : e ∈ TR.freeAt v) : e ∈ R.edgeSet :=
  ((TR.mem_freeAt).mp h).1.1

theorem glueR_uniq (hS : Sep B R v) {x : V} {a b c : Sym2 V} (h₁ : glueR v TB TR x a b)
    (h₂ : glueR v TB TR x a c) :
    b = c := by
  have nBR : ∀ {e}, e ∈ B.edgeSet → e ∈ R.edgeSet → False := fun hB hR ↦ hS.not_mem_right hB hR
  have nfreeB : ∀ {e g}, TB.r v e g → e ∈ TB.freeAt v → False :=
    fun hr hf ↦ ((TB.mem_freeAt).mp hf).2 _ hr
  have nfreeR : ∀ {e g}, TR.r v e g → e ∈ TR.freeAt v → False :=
    fun hr hf ↦ ((TR.mem_freeAt).mp hf).2 _ hr
  have incB : ∀ {y e g}, TB.r y e g → e ∈ B.edgeSet := fun hr ↦ (TB.inc hr).1
  have incR : ∀ {y e g}, TR.r y e g → e ∈ R.edgeSet := fun hr ↦ (TR.inc hr).1
  -- the matched/matched case
  have mm : ∀ {b c}, (Matched (LB v TB) (LR v TR) a b ∨
      Matched (LB v TB) (LR v TR) b a) →
      (Matched (LB v TB) (LR v TR) a c ∨
      Matched (LB v TB) (LR v TR) c a) → b = c := by
    intro b c hb hc
    rcases hb with ⟨i, hi₁, hi₂, rfl, rfl⟩ | ⟨i, hi₁, hi₂, rfl, ha⟩ <;>
      rcases hc with ⟨j, hj₁, hj₂, hj, rfl⟩ | ⟨j, hj₁, hj₂, rfl, hj⟩
    · rw [(nodup_toList _).getElem_inj_iff] at hj; subst hj; rfl
    · refine (nBR (mem_B_of_free v TB (lb_mem v TB hi₁)) ?_).elim
      rw [hj]; exact mem_R_of_free v TR (lr_mem v TR hj₂)
    · refine (nBR (mem_B_of_free v TB (lb_mem v TB hj₁)) ?_).elim
      rw [← hj, ha]; exact mem_R_of_free v TR (lr_mem v TR hi₂)
    · rw [ha, (nodup_toList _).getElem_inj_iff] at hj; subst hj; rfl
  rcases h₁ with h₁ | h₁ | ⟨hx₁, h₁⟩ <;> rcases h₂ with h₂ | h₂ | ⟨hx₂, h₂⟩
  · exact TB.uniq h₁ h₂
  · exact (nBR (incB h₁) (incR h₂)).elim
  · rw [hx₂] at h₁
    rcases h₂ with h₂ | h₂
    · exact (nfreeB h₁ (matched_left v TB TR h₂).1).elim
    · exact (nBR (incB h₁) (mem_R_of_free v TR (matched_left v TB TR h₂).2)).elim
  · exact (nBR (incB h₂) (incR h₁)).elim
  · exact TR.uniq h₁ h₂
  · rw [hx₂] at h₁
    rcases h₂ with h₂ | h₂
    · exact (nBR (mem_B_of_free v TB (matched_left v TB TR h₂).1) (incR h₁)).elim
    · exact (nfreeR h₁ (matched_left v TB TR h₂).2).elim
  · rw [hx₁] at h₂
    rcases h₁ with h₁ | h₁
    · exact (nfreeB h₂ (matched_left v TB TR h₁).1).elim
    · exact (nBR (incB h₂) (mem_R_of_free v TR (matched_left v TB TR h₁).2)).elim
  · rw [hx₁] at h₂
    rcases h₁ with h₁ | h₁
    · exact (nBR (mem_B_of_free v TB (matched_left v TB TR h₁).1) (incR h₂)).elim
    · exact (nfreeR h₂ (matched_left v TB TR h₁).2).elim
  · exact mm h₁ h₂

/-- The glued pairing of `B ⊔ R`. -/
def glue (hS : Sep B R v) : Transitions (B ⊔ R) where
  r := glueR v TB TR
  symm h := glueR_symm v TB TR h
  inc h := by
    rcases glueR_cases v TB TR h with h | h | ⟨rfl, ⟨he, -⟩ | ⟨he, -⟩⟩
    · exact ⟨edgeSet_mono le_sup_left (TB.inc h).1, (TB.inc h).2⟩
    · exact ⟨edgeSet_mono le_sup_right (TR.inc h).1, (TR.inc h).2⟩
    · obtain ⟨⟨h1, h2⟩, -⟩ := (TB.mem_freeAt).mp he
      exact ⟨edgeSet_mono le_sup_left h1, h2⟩
    · obtain ⟨⟨h1, h2⟩, -⟩ := (TR.mem_freeAt).mp he
      exact ⟨edgeSet_mono le_sup_right h1, h2⟩
  ne h := by
    rcases glueR_cases v TB TR h with h | h | ⟨-, ⟨he, hf⟩ | ⟨he, hf⟩⟩
    · exact TB.ne h
    · exact TR.ne h
    · rintro rfl; exact hS.not_mem_right (mem_B_of_free v TB he) (mem_R_of_free v TR hf)
    · rintro rfl; exact hS.not_mem_right (mem_B_of_free v TB hf) (mem_R_of_free v TR he)
  uniq h₁ h₂ := glueR_uniq v TB TR hS h₁ h₂

/-- A pair of the glued system between two `B`-edges is a pair of `TB`. -/
theorem glue_r_left (hS : Sep B R v) {x : V} {e f : Sym2 V} (h : (glue v TB TR hS).r x e f)
    (he : e ∈ B.edgeSet)
    (hf : f ∈ B.edgeSet) : TB.r x e f := by
  rcases glueR_cases v TB TR h with h | h | ⟨-, ⟨-, hf'⟩ | ⟨he', -⟩⟩
  · exact h
  · exact (hS.not_mem_right he (TR.inc h).1).elim
  · exact (hS.not_mem_right hf (mem_R_of_free v TR hf')).elim
  · exact (hS.not_mem_right he (mem_R_of_free v TR he')).elim

theorem glue_r_right (hS : Sep B R v) {x : V} {e f : Sym2 V} (h : (glue v TB TR hS).r x e f)
    (he : e ∈ R.edgeSet)
    (hf : f ∈ R.edgeSet) : TR.r x e f := by
  rcases glueR_cases v TB TR h with h | h | ⟨-, ⟨he', -⟩ | ⟨-, hf'⟩⟩
  · exact (hS.not_mem_right (TB.inc h).1 he).elim
  · exact h
  · exact (hS.not_mem_right (mem_B_of_free v TB he') he).elim
  · exact (hS.not_mem_right (mem_B_of_free v TB hf') hf).elim

theorem glue_twoBreaks (hS : Sep B R v) (hB : TB.TwoBreaks) (hR : TR.TwoBreaks) :
    (glue v TB TR hS).TwoBreaks := by
  intro u c hc
  rcases hS.isCycle_oneSide hc with hside | hside
  · obtain ⟨v₁, h₁, v₂, h₂, hne, hb₁, hb₂⟩ :=
      hB u (c.transfer B hside) (hc.transfer hside)
    rw [Walk.support_transfer] at h₁ h₂
    refine ⟨v₁, h₁, v₂, h₂, hne, ?_, ?_⟩ <;> rintro ⟨e₁, he₁, e₂, he₂, hne', hv₁, hv₂, hr⟩
    · exact hb₁ ⟨e₁, by rwa [Walk.edges_transfer], e₂, by rwa [Walk.edges_transfer], hne', hv₁,
        hv₂, glue_r_left v TB TR hS hr (hside e₁ he₁) (hside e₂ he₂)⟩
    · exact hb₂ ⟨e₁, by rwa [Walk.edges_transfer], e₂, by rwa [Walk.edges_transfer], hne', hv₁,
        hv₂, glue_r_left v TB TR hS hr (hside e₁ he₁) (hside e₂ he₂)⟩
  · obtain ⟨v₁, h₁, v₂, h₂, hne, hb₁, hb₂⟩ :=
      hR u (c.transfer R hside) (hc.transfer hside)
    rw [Walk.support_transfer] at h₁ h₂
    refine ⟨v₁, h₁, v₂, h₂, hne, ?_, ?_⟩ <;> rintro ⟨e₁, he₁, e₂, he₂, hne', hv₁, hv₂, hr⟩
    · exact hb₁ ⟨e₁, by rwa [Walk.edges_transfer], e₂, by rwa [Walk.edges_transfer], hne', hv₁,
        hv₂, glue_r_right v TB TR hS hr (hside e₁ he₁) (hside e₂ he₂)⟩
    · exact hb₂ ⟨e₁, by rwa [Walk.edges_transfer], e₂, by rwa [Walk.edges_transfer], hne', hv₁,
        hv₂, glue_r_right v TB TR hS hr (hside e₁ he₁) (hside e₂ he₂)⟩

/-- An unpaired `B`-edge of the glued system is one unpaired in `TB` and not matched at `v`. -/
theorem mem_freeAt_glue_left (hS : Sep B R v) (x : V) (f : Sym2 V) :
    (f ∈ (glue v TB TR hS).freeAt x ∧ f ∈ B.edgeSet) ↔
      (f ∈ TB.freeAt x ∧ ¬ (x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) f g)) := by
  rw [Transitions.mem_freeAt, Transitions.mem_freeAt]
  constructor
  · rintro ⟨⟨⟨-, hxf⟩, hfree⟩, hfB⟩
    refine ⟨⟨⟨hfB, hxf⟩, fun g hg ↦ hfree g (Or.inl hg)⟩, ?_⟩
    rintro ⟨hx, g, hg⟩
    exact hfree g (Or.inr (Or.inr ⟨hx, Or.inl hg⟩))
  · rintro ⟨⟨⟨hfB, hxf⟩, hfree⟩, hnm⟩
    refine ⟨⟨⟨edgeSet_mono le_sup_left hfB, hxf⟩, fun g hg ↦ ?_⟩, hfB⟩
    rcases hg with hg | hg | ⟨hx, hg | hg⟩
    · exact hfree g hg
    · exact hS.not_mem_right hfB (TR.inc hg).1
    · exact hnm ⟨hx, g, hg⟩
    · exact hS.not_mem_right hfB (mem_R_of_free v TR (matched_left v TB TR hg).2)

theorem mem_freeAt_glue_right (hS : Sep B R v) (x : V) (f : Sym2 V) :
    (f ∈ (glue v TB TR hS).freeAt x ∧ f ∈ R.edgeSet) ↔
      (f ∈ TR.freeAt x ∧ ¬ (x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) g f)) := by
  rw [Transitions.mem_freeAt, Transitions.mem_freeAt]
  constructor
  · rintro ⟨⟨⟨-, hxf⟩, hfree⟩, hfR⟩
    refine ⟨⟨⟨hfR, hxf⟩, fun g hg ↦ hfree g (Or.inr (Or.inl hg))⟩, ?_⟩
    rintro ⟨hx, g, hg⟩
    exact hfree g (Or.inr (Or.inr ⟨hx, Or.inr hg⟩))
  · rintro ⟨⟨⟨hfR, hxf⟩, hfree⟩, hnm⟩
    refine ⟨⟨⟨edgeSet_mono le_sup_right hfR, hxf⟩, fun g hg ↦ ?_⟩, hfR⟩
    rcases hg with hg | hg | ⟨hx, hg | hg⟩
    · exact hS.not_mem_right (TB.inc hg).1 hfR
    · exact hfree g hg
    · exact hS.not_mem_right (mem_B_of_free v TB (matched_left v TB TR hg).1) hfR
    · exact hnm ⟨hx, g, hg⟩

/-- The `B`-edges matched at `v` are the first `min(t_B, t_R)` entries of `LB`. -/
theorem matched_left_iff (f : Sym2 V) :
    (∃ g, Matched (LB v TB) (LR v TR) f g) ↔
      f ∈ (LB v TB).take (min (LB v TB).length (LR v TR).length) := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨g, i, h₁, h₂, rfl, -⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(LR v TR)[j]'(by omega), j, by omega, by omega, rfl, rfl⟩

theorem matched_right_iff (f : Sym2 V) :
    (∃ g, Matched (LB v TB) (LR v TR) g f) ↔
      f ∈ (LR v TR).take (min (LB v TB).length (LR v TR).length) := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨g, i, h₁, h₂, -, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(LB v TB)[j]'(by omega), j, by omega, by omega, rfl, rfl⟩

/-- Per vertex: gluing pairs `min(t_B, t_R)` ends at `v` and changes nothing elsewhere. -/
theorem card_freeAt_glue (hS : Sep B R v) (x : V) :
    #(TB.freeAt x) + #(TR.freeAt x) = #((glue v TB TR hS).freeAt x) +
      if x = v then 2 * min #(TB.freeAt v) #(TR.freeAt v) else 0 := by
  classical
  set m := min #(TB.freeAt v) #(TR.freeAt v)
  have hm : min (LB v TB).length (LR v TR).length = m := by simp [m]
  -- split each side into the edges still unpaired after gluing and the matched ones
  have hL : #(TB.freeAt x) = #(((glue v TB TR hS).freeAt x).filter (· ∈ B.edgeSet)) +
      #((TB.freeAt x).filter fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) f g) := by
    rw [← card_filter_add_card_filter_not (s := TB.freeAt x)
      (fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) f g), add_comm]
    congr 2
    ext f
    rw [mem_filter, mem_filter, mem_freeAt_glue_left]
  have hR : #(TR.freeAt x) = #(((glue v TB TR hS).freeAt x).filter (· ∈ R.edgeSet)) +
      #((TR.freeAt x).filter fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) g f) := by
    rw [← card_filter_add_card_filter_not (s := TR.freeAt x)
      (fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) g f), add_comm]
    congr 2
    ext f
    rw [mem_filter, mem_filter, mem_freeAt_glue_right]
  have hsplit := hS.card_filter_add (glue v TB TR hS) x
  by_cases hx : x = v
  · subst hx
    have hmL : (TB.freeAt x).filter (fun f ↦ x = x ∧ ∃ g, Matched (LB x TB) (LR x TR) f g) =
        ((LB x TB).take m).toFinset := by
      ext f
      rw [mem_filter, List.mem_toFinset, ← hm, ← matched_left_iff]
      constructor
      · exact fun h ↦ h.2.2
      · rintro ⟨g, hg⟩; exact ⟨(matched_left x TB TR hg).1, rfl, g, hg⟩
    have hmR : (TR.freeAt x).filter (fun f ↦ x = x ∧ ∃ g, Matched (LB x TB) (LR x TR) g f) =
        ((LR x TR).take m).toFinset := by
      ext f
      rw [mem_filter, List.mem_toFinset, ← hm, ← matched_right_iff]
      constructor
      · exact fun h ↦ h.2.2
      · rintro ⟨g, hg⟩; exact ⟨(matched_left x TB TR hg).2, rfl, g, hg⟩
    have cL : #(((LB x TB).take m).toFinset) = m := by
      rw [List.toFinset_card_of_nodup ((nodup_toList _).sublist (List.take_sublist _ _)),
        List.length_take]
      simp [m]
    have cR : #(((LR x TR).take m).toFinset) = m := by
      rw [List.toFinset_card_of_nodup ((nodup_toList _).sublist (List.take_sublist _ _)),
        List.length_take]
      simp [m]
    rw [hmL, cL] at hL
    rw [hmR, cR] at hR
    simp only [ite_true]
    omega
  · have e1 : (TB.freeAt x).filter (fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) f g) = ∅ :=
      filter_false_of_mem fun _ _ h ↦ hx h.1
    have e2 : (TR.freeAt x).filter (fun f ↦ x = v ∧ ∃ g, Matched (LB v TB) (LR v TR) g f) = ∅ :=
      filter_false_of_mem fun _ _ h ↦ hx h.1
    rw [e1, card_empty] at hL
    rw [e2, card_empty] at hR
    simp only [hx, ite_false]
    omega

/-- **Gluing.** Pairings of `B` and `R` with two breaks on every cycle combine into one of
`B ⊔ R` with `free(B) + free(R) − 2 min(t_B, t_R)` unpaired ends. -/
theorem exists_glue (hS : Sep B R v) (hB : TB.TwoBreaks) (hR : TR.TwoBreaks) :
    ∃ T : Transitions (B ⊔ R), T.TwoBreaks ∧
      T.freeCount + 2 * min #(TB.freeAt v) #(TR.freeAt v) = TB.freeCount + TR.freeCount := by
  refine ⟨glue v TB TR hS, glue_twoBreaks v TB TR hS hB hR, ?_⟩
  unfold Transitions.freeCount
  rw [← sum_add_distrib, sum_congr rfl fun x _ ↦ card_freeAt_glue v TB TR hS x, sum_add_distrib,
    sum_ite_eq' univ v]
  simp

/-! ### The path number of a glued graph -/

/-- **Gluing at a cut vertex.** If `B` and `R` meet only at `v`, then `p(B ⊔ R)` is the least
`(free(B) + free(R) − 2 min(t_B, t_R)) / 2` over pairings of `B` and `R` with two breaks on
every cycle, `t` being the number of unpaired edges at `v`. In path terms: a `B`-path and an
`R`-path that end at `v` join into one path, and nothing else joins. -/
theorem pathNumber_glue (hS : Sep B R v) :
    IsLeast {k | ∃ (TB : Transitions B) (TR : Transitions R), TB.TwoBreaks ∧ TR.TwoBreaks ∧
      (TB.freeCount + TR.freeCount - 2 * min #(TB.freeAt v) #(TR.freeAt v)) / 2 = k}
      (pathNumber (B ⊔ R)) := by
  obtain ⟨⟨T, hT, hTk⟩, hmin⟩ := pathNumber_isLeast (B ⊔ R)
  constructor
  · obtain ⟨TB, TR, hB, hR, hle⟩ := hS.exists_split T hT
    refine ⟨TB, TR, hB, hR, le_antisymm ?_ ?_⟩
    · rw [← hTk]; exact Nat.div_le_div_right (by omega)
    · obtain ⟨T', hT', heq⟩ := exists_glue v TB TR hS hB hR
      calc pathNumber (B ⊔ R) ≤ T'.freeCount / 2 := hmin ⟨T', hT', rfl⟩
        _ = _ := by congr 1; omega
  · rintro k ⟨TB, TR, hB, hR, rfl⟩
    obtain ⟨T', hT', heq⟩ := exists_glue v TB TR hS hB hR
    calc pathNumber (B ⊔ R) ≤ T'.freeCount / 2 := hmin ⟨T', hT', rfl⟩
      _ = _ := by congr 1; omega

end Glue

end Gallai
