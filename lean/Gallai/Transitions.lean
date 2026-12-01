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

theorem Follows.reverse {T : Transitions G} {a b : V} {p : G.Walk a b} (h : T.Follows p) :
    T.Follows p.reverse := by
  intro u hu hub hua e₁ he₁ e₂ he₂ hne h₁ h₂
  simp only [Walk.support_reverse, List.mem_reverse, Walk.edges_reverse] at hu he₁ he₂
  exact h u hu hua hub e₁ he₁ e₂ he₂ hne h₁ h₂

theorem Follows.copy {T : Transitions G} {a b a' b' : V} {p : G.Walk a b} (h : T.Follows p)
    (ha : a = a')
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
theorem Follows.takeUntil {T : Transitions G} {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (h : T.Follows p)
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

/-! ### The transition theorem -/

/-- A path of `G - e`, read in `G`. -/
def liftPath (e : Sym2 V) (P : GPath (G.deleteEdges {e})) : GPath G :=
  ⟨P.s, P.t, P.walk.mapLe (G.deleteEdges_le _), P.isPath.mapLe _⟩

@[simp] theorem liftPath_edges (e : Sym2 V) (P : GPath (G.deleteEdges {e})) :
    (liftPath e P).walk.edges = P.walk.edges := Walk.edges_mapLe_eq_edges _ _

theorem ne_of_mem_deleteEdges {e f : Sym2 V} (hf : f ∈ (G.deleteEdges {e}).edgeSet) : f ≠ e := by
  rw [edgeSet_deleteEdges] at hf; exact hf.2

theorem mem_deleteEdges {e f : Sym2 V} :
    f ∈ (G.deleteEdges {e}).edgeSet ↔ f ∈ G.edgeSet ∧ f ≠ e := by
  rw [edgeSet_deleteEdges]; rfl

omit [Fintype V] [DecidableEq V] in
/-- A path with an edge has two different ends. -/
theorem _root_.Gallai.GPath.ne_of_mem_edges {H : SimpleGraph V} (P : GPath H) {f : Sym2 V}
    (hf : f ∈ P.walk.edges) : P.s ≠ P.t := by
  obtain ⟨s, t, p, hp⟩ := P
  intro hst
  simp only at hst hf
  subst hst
  rw [Walk.isPath_iff_eq_nil] at hp
  subst hp
  simp at hf

/-- A path of `G - e` that has `y` as an end, turned around to start at `y`. -/
theorem exists_from {e : Sym2 V} (P : GPath (G.deleteEdges {e}))
    (hf : (T.restrict e).Follows P.walk) {y : V} (hy : y = P.s ∨ y = P.t) :
    ∃ (w : V) (R : G.Walk y w), R.IsPath ∧ T.Follows R ∧ R.edges.Perm P.walk.edges ∧
      (y = P.s → w = P.t) ∧ (y ≠ P.s → w = P.s) := by
  set Q : G.Walk P.s P.t := P.walk.mapLe (G.deleteEdges_le _)
  have hQ : Q.IsPath := P.isPath.mapLe _
  have hQf : T.Follows Q := Follows.mapLe hf
  have hQe : Q.edges = P.walk.edges := Walk.edges_mapLe_eq_edges _ _
  by_cases hs : y = P.s
  · exact ⟨P.t, Q.copy hs.symm rfl, (Walk.isPath_copy _ _ _).mpr hQ,
      hQf.copy _ _, by rw [Walk.edges_copy, hQe], fun _ ↦ rfl, fun h ↦ absurd hs h⟩
  · have ht : P.t = y := (hy.resolve_left hs).symm
    exact ⟨P.s, Q.reverse.copy ht rfl, (Walk.isPath_copy _ _ _).mpr hQ.reverse,
      hQf.reverse.copy _ _,
      by rw [Walk.edges_copy, Walk.edges_reverse, hQe]; exact List.reverse_perm _,
      fun h ↦ absurd h hs, fun _ ↦ rfl⟩

/-- **Transition theorem.** If every cycle has two breaks, there is a path decomposition that
follows the pairings, with `freeCount / 2` paths. -/
theorem exists_decomposition (n : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Transitions G), #G.edgeFinset = n → T.TwoBreaks →
    ∃ D : PathDecomposition G, (∀ P ∈ D.paths, T.Follows P.walk) ∧
      2 * D.paths.length = T.freeCount := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ T hn hT
  classical
  by_cases hE : G.edgeFinset = ∅
  · -- no edges: no paths, no free ends
    have hnot : ∀ f, f ∉ G.edgeSet := fun f hf ↦ by
      have : f ∈ G.edgeFinset := mem_edgeFinset.mpr hf
      simp [hE] at this
    have hfree : T.freeCount = 0 := by
      apply sum_eq_zero
      intro v _
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      exact hnot f (T.mem_freeAt.mp hf).1.1
    exact ⟨⟨[], by simp, fun f hf ↦ absurd hf (hnot f)⟩, by simp, by simp [hfree]⟩
  -- deleting one edge and recursing
  have step : ∀ x y, G.Adj x y → ∃ D' : PathDecomposition (G.deleteEdges {s(x, y)}),
      (∀ P ∈ D'.paths, (T.restrict s(x, y)).Follows P.walk) ∧
        2 * D'.paths.length = (T.restrict s(x, y)).freeCount := by
    intro x y hxy
    refine ih _ ?_ _ (T.restrict s(x, y)) rfl (hT.restrict _)
    rw [← hn]
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (edgeFinset_mono (G.deleteEdges_le _))]
    refine ⟨s(x, y), mem_edgeFinset.mpr hxy, fun h ↦ ?_⟩
    exact ne_of_mem_deleteEdges (mem_edgeFinset.mp h) rfl
  by_cases hF : ∃ v, (T.freeAt v).Nonempty
  · -- an unpaired end `x` of an edge `e = xy`
    obtain ⟨x, f, hf⟩ := hF
    obtain ⟨⟨hfG, hxf⟩, hfree⟩ := T.mem_freeAt.mp hf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    have hxy : G.Adj x y := hfG
    obtain ⟨D', hD'f, hD'n⟩ := step x y hxy
    have hcount := T.freeCount_restrict hxy.ne
    rw [if_pos hf, T.partners_eq_empty_of_free hf, card_empty] at hcount
    have hEdge : ∀ g, g ∈ D'.edgeList → g ≠ s(x, y) := fun g hg ↦
      ne_of_mem_deleteEdges ((D'.mem_edgeList_iff g).mp hg)
    by_cases hy : s(x, y) ∈ T.freeAt y
    · -- `e` unpaired at both ends: it becomes a path of its own
      rw [if_pos hy, T.partners_eq_empty_of_free hy, card_empty] at hcount
      let S : GPath G := ⟨x, y, Walk.cons hxy Walk.nil, by simp [Walk.cons_isPath_iff, hxy.ne]⟩
      have hflat : (S :: D'.paths.map (liftPath _)).flatMap (fun P ↦ P.walk.edges) =
          s(x, y) :: D'.edgeList := by
        simp [S, List.flatMap_map, PathDecomposition.edgeList]
      refine ⟨⟨S :: D'.paths.map (liftPath _), ?_, ?_⟩, ?_, ?_⟩
      · rw [hflat, List.nodup_cons]
        exact ⟨fun h ↦ hEdge _ h rfl, D'.nodup⟩
      · intro g hg
        by_cases hge : g = s(x, y)
        · exact ⟨S, List.mem_cons_self .., by simp [S, hge]⟩
        · obtain ⟨P, hP, hgP⟩ := D'.covers g (mem_deleteEdges.mpr ⟨hg, hge⟩)
          exact ⟨liftPath _ P, List.mem_cons_of_mem _ (List.mem_map_of_mem hP), by simpa⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP
        · intro u hu hux huy
          simp [S] at hu
          tauto
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
          exact Follows.mapLe (hD'f P' hP')
      · simp only [List.length_cons, List.length_map]
        omega
    · -- `e` paired at `y` with `e'`: attach `e` to the path that ends with `e'` at `y`
      obtain ⟨e', hpair⟩ : ∃ e', T.r y s(x, y) e' := by
        by_contra hc
        push Not at hc
        exact hy (T.mem_freeAt.mpr ⟨⟨hfG, Sym2.mem_mk_right x y⟩, hc⟩)
      rw [if_neg hy, T.card_partners_of_pair hpair] at hcount
      have he'G : e' ∈ G.edgeSet := (T.inc (T.symm hpair)).1
      have hye' : y ∈ e' := (T.inc (T.symm hpair)).2
      have he'ne : e' ≠ s(x, y) := (T.ne hpair).symm
      obtain ⟨P, hP, he'P⟩ := D'.covers e' (mem_deleteEdges.mpr ⟨he'G, he'ne⟩)
      have heP : s(x, y) ∉ P.walk.edges := fun h ↦
        ne_of_mem_deleteEdges (P.walk.edges_subset_edgeSet h) rfl
      have hend := T.end_of_partner (liftPath _ P).isPath (Follows.mapLe (hD'f P hP))
        (by simpa using heP) (by simpa using he'P) hye' hpair
      obtain ⟨w, R, hR, hRf, hRe, -, -⟩ := T.exists_from P (hD'f P hP) hend
      have heR : s(x, y) ∉ R.edges := fun h ↦ heP (hRe.mem_iff.mp h)
      have he'R : e' ∈ R.edges := hRe.mem_iff.mpr he'P
      -- `x` is not on `R`, otherwise we close a loop
      have hx : x ∉ R.support := by
        intro hx
        have hR' := hR.takeUntil hx
        have hR'f := hRf.takeUntil hR hx
        have heR' : s(x, y) ∉ (R.takeUntil x hx).edges := fun h ↦
          heR (R.edges_takeUntil_subset_edges hx h)
        obtain ⟨g, hg, hyg⟩ := (Walk.mem_support_iff_exists_mem_edges.mp
          (R.takeUntil x hx).start_mem_support).resolve_left hxy.ne.symm
        have hge' : g = e' := hR.eq_of_start (R.edges_takeUntil_subset_edges hx hg) he'R hyg hye'
        subst hge'
        exact T.not_close hT hxy hR' hR'f heR' hg hye' hpair
      let N : G.Walk x w := Walk.cons hxy R
      have hN : N.IsPath := (Walk.cons_isPath_iff hxy R).mpr ⟨hR, hx⟩
      have hNf : T.Follows N := by
        intro u hu hux huw e₁ he₁ e₂ he₂ hne h₁ h₂
        have huR : u ∈ R.support := by
          simp only [N, Walk.support_cons, List.mem_cons] at hu
          exact hu.resolve_left hux
        simp only [N, Walk.edges_cons, List.mem_cons] at he₁ he₂
        by_cases huy : u = y
        · subst huy
          have hcase : ∀ g, g = s(x, u) ∨ g ∈ R.edges → u ∈ g → g = s(x, u) ∨ g = e' := by
            rintro g (rfl | hg) hug
            · exact Or.inl rfl
            · exact Or.inr (hR.eq_of_start hg he'R hug hye')
          rcases hcase e₁ he₁ h₁ with rfl | rfl <;> rcases hcase e₂ he₂ h₂ with rfl | rfl
          · exact absurd rfl hne
          · exact hpair
          · exact T.symm hpair
          · exact absurd rfl hne
        · have hnot : ∀ g, g = s(x, y) ∨ g ∈ R.edges → u ∈ g → g ∈ R.edges := by
            rintro g (rfl | hg) hug
            · simp only [Sym2.mem_iff] at hug; tauto
            · exact hg
          exact hRf u huR huy huw e₁ (hnot e₁ he₁ h₁) e₂ (hnot e₂ he₂ h₂) hne h₁ h₂
      -- replace `P` by the extended path
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hP
      let NP : GPath G := ⟨x, w, N, hN⟩
      have hperm : List.Perm ((NP :: (l₁ ++ l₂).map (liftPath _)).flatMap (fun P ↦ P.walk.edges))
          (s(x, y) :: D'.edgeList) := by
        have h1 : List.Perm D'.edgeList
            (P.walk.edges ++ (l₁ ++ l₂).flatMap (fun P ↦ P.walk.edges)) := by
          rw [PathDecomposition.edgeList, hsplit]
          have := (List.perm_middle (a := P) (l₁ := l₁) (l₂ := l₂)).flatMap_right
            (fun P ↦ P.walk.edges)
          simpa using this
        simp only [List.flatMap_cons, NP, N, Walk.edges_cons, List.flatMap_map, liftPath_edges,
          List.cons_append]
        exact List.Perm.cons _ ((hRe.append_right _).trans h1.symm)
      refine ⟨⟨NP :: (l₁ ++ l₂).map (liftPath _), ?_, ?_⟩, ?_, ?_⟩
      · rw [hperm.nodup_iff, List.nodup_cons]
        exact ⟨fun h ↦ hEdge _ h rfl, D'.nodup⟩
      · intro g hg
        by_cases hge : g = s(x, y)
        · exact ⟨NP, List.mem_cons_self .., by simp [NP, N, hge]⟩
        · obtain ⟨P₂, hP₂, hgP₂⟩ := D'.covers g (mem_deleteEdges.mpr ⟨hg, hge⟩)
          rw [hsplit, List.mem_append, List.mem_cons] at hP₂
          rcases hP₂ with h | rfl | h
          · exact ⟨liftPath _ P₂, List.mem_cons_of_mem _ (List.mem_map_of_mem
              (List.mem_append_left _ h)), by simpa⟩
          · exact ⟨NP, List.mem_cons_self .., by
              simp only [NP, N, Walk.edges_cons, List.mem_cons]
              exact Or.inr (hRe.mem_iff.mpr hgP₂)⟩
          · exact ⟨liftPath _ P₂, List.mem_cons_of_mem _ (List.mem_map_of_mem
              (List.mem_append_right _ h)), by simpa⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact hNf
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hQ
          have : P' ∈ D'.paths := by
            rw [hsplit]; rcases List.mem_append.mp hP' with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
          exact Follows.mapLe (hD'f P' this)
      · have hlen : D'.paths.length = (l₁ ++ l₂).length + 1 := by
          rw [hsplit]; simp; omega
        simp only [List.length_cons, List.length_map]
        omega
  · -- no unpaired ends anywhere: deleting an edge leaves one path, which closes a loop
    push Not at hF
    exfalso
    have hfree0 : ∀ v, T.freeAt v = ∅ := hF
    have hF0 : T.freeCount = 0 := by simp [freeCount, hfree0]
    obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr hE
    induction f using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := mem_edgeFinset.mp hf
    have paired : ∀ v ∈ s(x, y), ∃ g, T.r v s(x, y) g := by
      intro v hv
      by_contra hc
      push Not at hc
      have : s(x, y) ∈ T.freeAt v := T.mem_freeAt.mpr ⟨⟨hxy, hv⟩, hc⟩
      simp [hfree0] at this
    obtain ⟨ex, hpx⟩ := paired x (Sym2.mem_mk_left x y)
    obtain ⟨ey, hpy⟩ := paired y (Sym2.mem_mk_right x y)
    obtain ⟨D', hD'f, hD'n⟩ := step x y hxy
    have hcount := T.freeCount_restrict hxy.ne
    rw [if_neg (T.not_mem_freeAt_of_pair hpx), if_neg (T.not_mem_freeAt_of_pair hpy),
      T.card_partners_of_pair hpx, T.card_partners_of_pair hpy, hF0] at hcount
    -- exactly one path
    obtain ⟨P, hDP⟩ : ∃ P, D'.paths = [P] := by
      match h : D'.paths with
      | [P] => exact ⟨P, rfl⟩
      | [] => rw [h] at hD'n; simp at hD'n; omega
      | _ :: _ :: _ => rw [h] at hD'n; simp at hD'n; omega
    have hcov : ∀ g, g ∈ G.edgeSet → g ≠ s(x, y) → g ∈ P.walk.edges := by
      intro g hg hne
      obtain ⟨P₂, hP₂, hgP₂⟩ := D'.covers g (mem_deleteEdges.mpr ⟨hg, hne⟩)
      rw [hDP, List.mem_singleton] at hP₂
      exact hP₂ ▸ hgP₂
    have hPf := hD'f P (by simp [hDP])
    have heP : s(x, y) ∉ P.walk.edges := fun h ↦
      ne_of_mem_deleteEdges (P.walk.edges_subset_edgeSet h) rfl
    have hexP := hcov ex (T.inc (T.symm hpx)).1 (T.ne hpx).symm
    have heyP := hcov ey (T.inc (T.symm hpy)).1 (T.ne hpy).symm
    have hxend := T.end_of_partner (liftPath _ P).isPath (Follows.mapLe hPf)
      (by simpa using heP) (by simpa using hexP) (T.inc (T.symm hpx)).2 hpx
    have hyend := T.end_of_partner (liftPath _ P).isPath (Follows.mapLe hPf)
      (by simpa using heP) (by simpa using heyP) (T.inc (T.symm hpy)).2 hpy
    obtain ⟨w, R, hR, hRf, hRe, hws, hwns⟩ := T.exists_from P hPf hyend
    have hst := P.ne_of_mem_edges heyP
    -- the far end of `R` is `x`
    have hwx : w = x := by
      by_cases hys : y = P.s
      · rw [hws hys]
        rcases hxend with hxs | hxt
        · exact absurd (hys.trans hxs.symm) hxy.ne.symm
        · exact hxt.symm
      · rw [hwns hys]
        have hyt : y = P.t := hyend.resolve_left hys
        rcases hxend with hxs | hxt
        · exact hxs.symm
        · exact absurd (hyt.trans hxt.symm) hxy.ne.symm
    subst hwx
    exact T.not_close hT hxy hR hRf (fun h ↦ heP (hRe.mem_iff.mp h))
      (hRe.mem_iff.mpr heyP) (T.inc (T.symm hpy)).2 hpy

/-- **Upper bound from pairings:** if every cycle has two breaks, `p(G) ≤ freeCount / 2`. -/
theorem pathNumber_le [DecidableRel G.Adj] (hT : T.TwoBreaks) :
    pathNumber G ≤ T.freeCount / 2 := by
  obtain ⟨D, -, hD⟩ := exists_decomposition _ G T rfl hT
  have := Gallai.pathNumber_le D
  omega

end Transitions

end Gallai
