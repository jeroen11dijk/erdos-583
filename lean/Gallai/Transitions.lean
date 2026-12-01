import Gallai.Forest

/-!
# Transition systems

A *transition system* pairs up some of the edges at each vertex ("a path goes straight on
from this edge into that one"). A vertex `v` is a **break** of a cycle `c` if the two edges
of `c` at `v` are not paired with each other.

Main result (`exists_decomposition`): if **every cycle has at least two breaks**, the graph
has a path decomposition that follows the pairings, with exactly
`(number of unpaired edge-ends) / 2` paths. This is the paper's "Upper bound" without the
cactus: the cactus only has to supply good pairings.

The proof is induction on the number of edges: delete an edge `e = xy` at an unpaired end
`x`, decompose the rest, and put `e` back (as its own path, or attached to the path that
ends at `y`). If attaching it would close a loop, that loop is a cycle with at most one
break. This file proves the lemma behind that step (`not_close`).
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At each vertex, a partial pairing of the edges there. -/
structure Transitions (G : SimpleGraph V) where
  /-- `r v a b`: at `v`, edge `a` is paired with edge `b`. -/
  r : V → Sym2 V → Sym2 V → Prop
  symm : ∀ {v a b}, r v a b → r v b a
  inc : ∀ {v a b}, r v a b → a ∈ G.incidenceSet v
  ne : ∀ {v a b}, r v a b → a ≠ b
  uniq : ∀ {v a b c}, r v a b → r v a c → b = c

namespace Transitions

variable {G : SimpleGraph V} (T : Transitions G)

/-- `v` is a break of the cycle `c`: no two edges of `c` at `v` are paired. -/
def IsBreak {u : V} (c : G.Walk u u) (v : V) : Prop :=
  ¬ ∃ e₁ ∈ c.edges, ∃ e₂ ∈ c.edges, e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂ ∧ T.r v e₁ e₂

/-- Every cycle has two different breaks. -/
def TwoBreaks : Prop := ∀ (u : V) (c : G.Walk u u), c.IsCycle →
  ∃ v₁ ∈ c.support, ∃ v₂ ∈ c.support, v₁ ≠ v₂ ∧ T.IsBreak c v₁ ∧ T.IsBreak c v₂

/-- A walk *follows* `T`: at every inner vertex, its edges there are paired. -/
def Follows {a b : V} (p : G.Walk a b) : Prop :=
  ∀ u ∈ p.support, u ≠ a → u ≠ b → ∀ e₁ ∈ p.edges, ∀ e₂ ∈ p.edges, e₁ ≠ e₂ → u ∈ e₁ → u ∈ e₂ →
    T.r u e₁ e₂

theorem Follows.reverse {a b : V} {p : G.Walk a b} (h : T.Follows p) : T.Follows p.reverse := by
  intro u hu hub hua e₁ he₁ e₂ he₂ hne h₁ h₂
  simp only [Walk.support_reverse, List.mem_reverse, Walk.edges_reverse] at hu he₁ he₂
  exact h u hu hua hub e₁ he₁ e₂ he₂ hne h₁ h₂

theorem Follows.copy {a b a' b' : V} {p : G.Walk a b} (h : T.Follows p) (ha : a = a')
    (hb : b = b') : T.Follows (p.copy ha hb) := by
  subst ha hb; simpa using h

end Transitions

/-! ### Small facts about paths -/

theorem exists_two_of_two_le_countP {α : Type*} {l : List α} (hl : l.Nodup) (P : α → Bool)
    (h : 2 ≤ l.countP P) : ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ P a ∧ P b := by
  rw [List.countP_eq_length_filter] at h
  match hf : l.filter P with
  | [] => simp [hf] at h
  | [_] => simp [hf] at h
  | a :: b :: t =>
    have ha : a ∈ l.filter P := by rw [hf]; simp
    have hb : b ∈ l.filter P := by rw [hf]; simp
    have hnd : (a :: b :: t).Nodup := hf ▸ hl.filter P
    rw [List.mem_filter] at ha hb
    exact ⟨a, ha.1, b, hb.1, by simp at hnd; exact hnd.1.1, ha.2, hb.2⟩

/-- An inner vertex of a path lies on two different path edges. -/
theorem _root_.SimpleGraph.Walk.IsPath.two_edges_inner {G : SimpleGraph V} {a b u : V}
    {p : G.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ e₁ ∈ p.edges, ∃ e₂ ∈ p.edges, e₁ ≠ e₂ ∧ u ∈ e₁ ∧ u ∈ e₂ := by
  have heven := (hp.isTrail.even_countP_edges_iff u).mpr fun _ ↦ ⟨hua, hub⟩
  obtain ⟨e, he, hue⟩ := (Walk.mem_support_iff_exists_mem_edges.mp hu).resolve_left hub
  have hpos : 0 < p.edges.countP fun e ↦ u ∈ e := List.countP_pos_iff.mpr ⟨e, he, by simpa⟩
  have h2 : 2 ≤ p.edges.countP fun e ↦ u ∈ e := by
    obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨e₁, h₁, e₂, h₂, hne, hu₁, hu₂⟩ := exists_two_of_two_le_countP hp.isTrail.edges_nodup _ h2
  exact ⟨e₁, h₁, e₂, h₂, hne, by simpa using hu₁, by simpa using hu₂⟩

/-- At its start, a path has only one edge. -/
theorem _root_.SimpleGraph.Walk.IsPath.eq_of_start {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ p.edges) (h₂ : e₂ ∈ p.edges) (ha₁ : a ∈ e₁)
    (ha₂ : a ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  have := card_le_countP hp.isTrail.edges_nodup (fun e ↦ a ∈ e) {e₁, e₂} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> simp_all)
  rw [card_pair hne] at this
  have h1 := hp.countP_le_start a
  simp at h1
  omega

theorem _root_.SimpleGraph.Walk.IsPath.eq_of_end {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ p.edges) (h₂ : e₂ ∈ p.edges) (hb₁ : b ∈ e₁)
    (hb₂ : b ∈ e₂) : e₁ = e₂ :=
  hp.reverse.eq_of_start (by simpa using h₁) (by simpa using h₂) hb₁ hb₂

/-- At an inner vertex, a path has at most two edges: any third one is one of them. -/
theorem _root_.SimpleGraph.Walk.IsPath.mem_pair_of_inner {G : SimpleGraph V} {a b u : V}
    {p : G.Walk a b} (hp : p.IsPath) {e₁ e₂ e : Sym2 V} (h₁ : e₁ ∈ p.edges) (h₂ : e₂ ∈ p.edges)
    (he : e ∈ p.edges) (hne : e₁ ≠ e₂) (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) (hu : u ∈ e) :
    e = e₁ ∨ e = e₂ := by
  by_contra hc
  push Not at hc
  have := card_le_countP hp.isTrail.edges_nodup (fun e ↦ u ∈ e) {e, e₁, e₂} (by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp_all)
  rw [card_insert_of_notMem (by simp [hc.1, hc.2]), card_pair hne] at this
  have := hp.countP_le_two u
  omega

namespace Transitions

variable {G : SimpleGraph V} (T : Transitions G)

/-- Following `T` passes to initial segments of a path. -/
theorem Follows.takeUntil {a b x : V} {p : G.Walk a b} (hp : p.IsPath) (h : T.Follows p)
    (hx : x ∈ p.support) : T.Follows (p.takeUntil x hx) := by
  intro u hu hua hux e₁ he₁ e₂ he₂ hne h₁ h₂
  have he₁' := p.edges_takeUntil_subset_edges hx he₁
  have he₂' := p.edges_takeUntil_subset_edges hx he₂
  have hub : u ≠ b := by
    rintro rfl
    exact hne (hp.eq_of_end he₁' he₂' h₁ h₂)
  exact h u (p.support_takeUntil_subset_support hx hu) hua hub e₁ he₁' e₂ he₂' hne h₁ h₂

/-- **Closing a loop is impossible.** A path from `y` to `x` that follows `T`, closed by the
edge `xy` (paired at `y` with the path's edge there), is a cycle whose only possible break is
`x`. -/
theorem not_close (hT : T.TwoBreaks) {x y : V} (hxy : G.Adj x y) {p : G.Walk y x}
    (hp : p.IsPath) (hf : T.Follows p) (he : s(x, y) ∉ p.edges) {e' : Sym2 V}
    (he' : e' ∈ p.edges) (hye' : y ∈ e') (hpair : T.r y s(x, y) e') : False := by
  have hC : (Walk.cons hxy p).IsCycle := (Walk.cons_isCycle_iff p hxy).mpr ⟨hp, he⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hne, hb₁, hb₂⟩ := hT x _ hC
  have key : ∀ v ∈ (Walk.cons hxy p).support, v ≠ x → ¬ T.IsBreak (Walk.cons hxy p) v := by
    intro v hv hvx hb
    apply hb
    have hvp : v ∈ p.support := by
      simp only [Walk.support_cons, List.mem_cons] at hv
      exact hv.resolve_left hvx
    by_cases hvy : v = y
    · subst hvy
      refine ⟨s(x, v), by simp, e', by simp [he'], fun h ↦ he (h ▸ he'), Sym2.mem_mk_right x v,
        hye', hpair⟩
    · obtain ⟨e₁, h₁, e₂, h₂, hne₁₂, hv₁, hv₂⟩ := hp.two_edges_inner hvp hvy hvx
      exact ⟨e₁, by simp [h₁], e₂, by simp [h₂], hne₁₂, hv₁, hv₂,
        hf v hvp hvy hvx e₁ h₁ e₂ h₂ hne₁₂ hv₁ hv₂⟩
  rcases eq_or_ne v₁ x with rfl | h₁
  · exact key v₂ hv₂ (Ne.symm hne) hb₂
  · exact key v₁ hv₁ h₁ hb₁

/-- If a path follows `T` and contains an edge `e'` at `y` that `T` pairs with an edge `e`
outside the path, then `y` is an end of the path. -/
theorem end_of_partner {a b y : V} {p : G.Walk a b} (hp : p.IsPath) (hf : T.Follows p)
    {e e' : Sym2 V} (he : e ∉ p.edges) (he' : e' ∈ p.edges) (hye' : y ∈ e') (hpair : T.r y e e') :
    y = a ∨ y = b := by
  by_contra hc
  push Not at hc
  have hyp : y ∈ p.support := mem_support_of_mem_edge he' hye'
  obtain ⟨e₁, h₁, e₂, h₂, hne, hy₁, hy₂⟩ := hp.two_edges_inner hyp hc.1 hc.2
  -- the other path edge at `y` is paired with `e'`, but `e'` is already paired with `e`
  have hother : ∃ f ∈ p.edges, f ≠ e' ∧ y ∈ f := by
    rcases hp.mem_pair_of_inner h₁ h₂ he' hne hy₁ hy₂ hye' with rfl | rfl
    · exact ⟨e₂, h₂, Ne.symm hne, hy₂⟩
    · exact ⟨e₁, h₁, hne, hy₁⟩
  obtain ⟨f, hf', hfe', hyf⟩ := hother
  have hr := hf y hyp hc.1 hc.2 e' he' f hf' (Ne.symm hfe') hye' hyf
  have := T.uniq hr (T.symm hpair)
  subst this
  exact he hf'

/-! ### Deleting an edge -/

/-- Delete the edge `e`: keep the pairs that don't involve `e`. -/
def restrict (e : Sym2 V) : Transitions (G.deleteEdges {e}) where
  r v a b := T.r v a b ∧ a ≠ e ∧ b ≠ e
  symm h := ⟨T.symm h.1, h.2.2, h.2.1⟩
  inc h := by
    have := T.inc h.1
    exact ⟨by rw [edgeSet_deleteEdges]; exact ⟨this.1, h.2.1⟩, this.2⟩
  ne h := T.ne h.1
  uniq h₁ h₂ := T.uniq h₁.1 h₂.1

theorem TwoBreaks.restrict {T : Transitions G} (hT : T.TwoBreaks) (e : Sym2 V) :
    (T.restrict e).TwoBreaks := by
  intro u c hc
  obtain ⟨v₁, h₁, v₂, h₂, hne, hb₁, hb₂⟩ :=
    hT u (c.mapLe (G.deleteEdges_le _)) ((Walk.isCycle_mapLe _).mpr hc)
  rw [Walk.support_mapLe_eq_support] at h₁ h₂
  refine ⟨v₁, h₁, v₂, h₂, hne, ?_, ?_⟩ <;> rintro ⟨e₁, he₁, e₂, he₂, hne', hv₁, hv₂, hr⟩
  · exact hb₁ ⟨e₁, by rwa [Walk.edges_mapLe_eq_edges], e₂, by rwa [Walk.edges_mapLe_eq_edges],
      hne', hv₁, hv₂, hr.1⟩
  · exact hb₂ ⟨e₁, by rwa [Walk.edges_mapLe_eq_edges], e₂, by rwa [Walk.edges_mapLe_eq_edges],
      hne', hv₁, hv₂, hr.1⟩

theorem Follows.mapLe {T : Transitions G} {e : Sym2 V} {a b : V}
    {p : (G.deleteEdges {e}).Walk a b} (h : (T.restrict e).Follows p) :
    T.Follows (p.mapLe (G.deleteEdges_le _)) := by
  intro u hu hua hub e₁ he₁ e₂ he₂ hne h₁ h₂
  rw [Walk.support_mapLe_eq_support] at hu
  rw [Walk.edges_mapLe_eq_edges] at he₁ he₂
  exact (h u hu hua hub e₁ he₁ e₂ he₂ hne h₁ h₂).1

/-! ### Counting unpaired edge-ends -/

/-- The unpaired edges at `v`. -/
noncomputable def freeAt [DecidableRel G.Adj] (v : V) : Finset (Sym2 V) := by
  classical exact (G.incidenceFinset v).filter fun f ↦ ∀ g, ¬ T.r v f g

/-- The number of unpaired edge-ends. -/
noncomputable def freeCount [DecidableRel G.Adj] : ℕ := ∑ v, #(T.freeAt v)

/-- The edges at `v` that are paired with `e`. -/
noncomputable def partners [DecidableRel G.Adj] (e : Sym2 V) (v : V) : Finset (Sym2 V) := by
  classical exact (G.incidenceFinset v).filter fun f ↦ T.r v f e

theorem mem_freeAt [DecidableRel G.Adj] {v : V} {f : Sym2 V} :
    f ∈ T.freeAt v ↔ (f ∈ G.edgeSet ∧ v ∈ f) ∧ ∀ g, ¬ T.r v f g := by
  classical
  unfold freeAt
  rw [mem_filter, mem_incidenceFinset]
  rfl

theorem mem_partners [DecidableRel G.Adj] {e : Sym2 V} {v : V} {f : Sym2 V} :
    f ∈ T.partners e v ↔ (f ∈ G.edgeSet ∧ v ∈ f) ∧ T.r v f e := by
  classical
  unfold partners
  rw [mem_filter, mem_incidenceFinset]
  rfl

/-- Per vertex: deleting `e` frees `e`'s partner and loses `e` itself. -/
theorem card_freeAt_restrict [DecidableRel G.Adj] (e : Sym2 V)
    [DecidableRel (G.deleteEdges {e}).Adj] (v : V) :
    #((T.restrict e).freeAt v) + (if e ∈ T.freeAt v then 1 else 0) =
      #(T.freeAt v) + #(T.partners e v) := by
  classical
  set A := (T.restrict e).freeAt v
  set B : Finset (Sym2 V) := if e ∈ T.freeAt v then {e} else ∅
  have hB : #B = if e ∈ T.freeAt v then 1 else 0 := by
    simp only [B]; split_ifs <;> simp
  have hA : ∀ f, f ∈ A ↔ ((f ∈ G.edgeSet ∧ f ≠ e) ∧ v ∈ f) ∧
      ∀ g, ¬ (T.r v f g ∧ f ≠ e ∧ g ≠ e) := by
    intro f
    rw [mem_freeAt, edgeSet_deleteEdges]
    rfl
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    simp only [B] at hfB
    split_ifs at hfB
    · rw [mem_singleton] at hfB
      exact ((hA f).mp hfA).1.1.2 hfB
    · simp at hfB
  have hCD : Disjoint (T.freeAt v) (T.partners e v) := by
    rw [Finset.disjoint_left]
    intro f hfC hfD
    exact (T.mem_freeAt.mp hfC).2 e (T.mem_partners.mp hfD).2
  have hunion : A ∪ B = T.freeAt v ∪ T.partners e v := by
    ext f
    rw [mem_union, mem_union, hA, T.mem_freeAt, T.mem_partners]
    simp only [B]
    constructor
    · rintro (⟨⟨⟨hfG, hfe⟩, hvf⟩, hfree⟩ | hfB)
      · by_cases hex : ∃ g, T.r v f g
        · obtain ⟨g, hg⟩ := hex
          have hge : g = e := by
            by_contra hge; exact hfree g ⟨hg, hfe, hge⟩
          subst hge
          exact Or.inr ⟨⟨hfG, hvf⟩, hg⟩
        · push Not at hex
          exact Or.inl ⟨⟨hfG, hvf⟩, hex⟩
      · split_ifs at hfB with he
        · rw [mem_singleton] at hfB
          subst hfB
          exact Or.inl (T.mem_freeAt.mp he)
        · simp at hfB
    · rintro (⟨⟨hfG, hvf⟩, hfree⟩ | ⟨⟨hfG, hvf⟩, hr⟩)
      · by_cases hfe : f = e
        · subst hfe
          right
          rw [if_pos (T.mem_freeAt.mpr ⟨⟨hfG, hvf⟩, hfree⟩), mem_singleton]
        · exact Or.inl ⟨⟨⟨hfG, hfe⟩, hvf⟩, fun g hg ↦ hfree g hg.1⟩
      · refine Or.inl ⟨⟨⟨hfG, T.ne hr⟩, hvf⟩, fun g hg ↦ hg.2.2 (T.uniq hg.1 hr)⟩
  have := congrArg card hunion
  rw [card_union_of_disjoint hAB, card_union_of_disjoint hCD, hB] at this
  exact this

theorem partners_eq_empty_of_free [DecidableRel G.Adj] {e : Sym2 V} {v : V}
    (he : e ∈ T.freeAt v) : T.partners e v = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro f hf
  exact (T.mem_freeAt.mp he).2 f (T.symm (T.mem_partners.mp hf).2)

theorem card_partners_of_pair [DecidableRel G.Adj] {e g : Sym2 V} {v : V} (h : T.r v e g) :
    #(T.partners e v) = 1 := by
  rw [card_eq_one]
  refine ⟨g, eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf ↦ ?_⟩⟩
  · have := T.inc (T.symm h)
    exact T.mem_partners.mpr ⟨this, T.symm h⟩
  · exact T.uniq (T.symm (T.mem_partners.mp hf).2) h

theorem not_mem_freeAt_of_pair [DecidableRel G.Adj] {e g : Sym2 V} {v : V} (h : T.r v e g) :
    e ∉ T.freeAt v := fun he ↦ (T.mem_freeAt.mp he).2 g h

/-- Deleting `e = xy` changes the number of unpaired ends only at `x` and `y`. -/
theorem freeCount_restrict [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y)
    [DecidableRel (G.deleteEdges {s(x, y)}).Adj] :
    (T.restrict s(x, y)).freeCount + ((if s(x, y) ∈ T.freeAt x then 1 else 0) +
      (if s(x, y) ∈ T.freeAt y then 1 else 0)) =
      T.freeCount + (#(T.partners s(x, y) x) + #(T.partners s(x, y) y)) := by
  classical
  have hout : ∀ v, v ≠ x → v ≠ y →
      (if s(x, y) ∈ T.freeAt v then 1 else 0) = 0 ∧ #(T.partners s(x, y) v) = 0 := by
    intro v hvx hvy
    have hv : v ∉ s(x, y) := by simp [hvx, hvy]
    refine ⟨if_neg fun h ↦ hv (T.mem_freeAt.mp h).1.2, card_eq_zero.mpr ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    exact hv (T.inc (T.symm (T.mem_partners.mp hf).2)).2
  have hsum : ∀ (g : V → ℕ), (∀ v, v ≠ x → v ≠ y → g v = 0) → ∑ v, g v = g x + g y := by
    intro g hg
    rw [← sum_subset (subset_univ {x, y}) (fun v _ hv ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hv; exact hg v hv.1 hv.2), sum_pair hxy]
  have h1 := hsum (fun v ↦ if s(x, y) ∈ T.freeAt v then 1 else 0) fun v h₁ h₂ ↦ (hout v h₁ h₂).1
  have h2 := hsum (fun v ↦ #(T.partners s(x, y) v)) fun v h₁ h₂ ↦ (hout v h₁ h₂).2
  rw [← h1, ← h2, freeCount, freeCount, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ T.card_freeAt_restrict _ v

end Transitions

end Gallai
