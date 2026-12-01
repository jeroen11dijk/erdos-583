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

end Transitions

end Gallai
