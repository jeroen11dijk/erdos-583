import Gallai.Cactus
import Gallai.Transitions
import Gallai.FreeBreak

/-!
# The cactus theorem: upper bound

Paper: vault `Proofs/Cactus theorem.md`, "Upper bound". We build pairings on a cactus:
* at a vertex of degree `≥ 3`: the free-break lemma, with classes = cycles;
* at a vertex of degree 2: pair its two edges, except at one chosen vertex per hanging cycle.
Every cycle then has two breaks (`twoBreaks`), and there are at most `odd + 2h` unpaired
ends (`freeCount_le`), so the transition theorem gives `p ≤ odd/2 + h`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Cycles meet a vertex in at most two edges -/

theorem _root_.SimpleGraph.Walk.IsCycle.countP_le_two {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (v : V) : c.edges.countP (fun e ↦ v ∈ e) ≤ 2 := by
  by_cases hv : v ∈ c.support
  · have hperm := (c.rotate_edges v hv).perm
    rw [← hperm.countP_eq]
    have hc' : (c.rotate v hv).IsCycle := (Walk.isCycle_rotate hv).mpr hc
    generalize c.rotate v hv = c' at hc'
    cases c' with
    | nil => exact absurd hc' Walk.IsCycle.not_of_nil
    | cons h p =>
      have hp := ((Walk.cons_isCycle_iff p h).mp hc').1
      have := hp.countP_le_end v
      rw [if_pos rfl] at this
      rw [Walk.edges_cons, List.countP_cons]
      split_ifs <;> omega
  · have : c.edges.countP (fun e ↦ v ∈ e) = 0 := by
      rw [List.countP_eq_zero]
      intro e he hve
      exact hv (mem_support_of_mem_edge he (by simpa using hve))
    omega

/-! ### Classes: the cycle an edge lies on -/

/-- The class of an edge: its cycle (in a cactus there is at most one), or itself if it lies on
no cycle. -/
noncomputable def cls (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V) :
    Finset (Sym2 V) ⊕ Sym2 V := by
  classical exact if h : ∃ S ∈ cycleSets G, f ∈ S then Sum.inl h.choose else Sum.inr f

theorem cls_of_mem (hG : IsCactus G) {S : Finset (Sym2 V)} (hS : S ∈ cycleSets G) {f : Sym2 V}
    (hf : f ∈ S) : cls G f = Sum.inl S := by
  classical
  have h : ∃ S ∈ cycleSets G, f ∈ S := ⟨S, hS, hf⟩
  unfold cls
  rw [dif_pos h]
  congr 1
  obtain ⟨hS₀, hf₀⟩ := h.choose_spec
  exact hG.2 _ hS₀ _ hS ⟨f, mem_inter.mpr ⟨hf₀, hf⟩⟩

theorem mem_of_cls_eq_inl {f : Sym2 V} {S : Finset (Sym2 V)} (h : cls G f = Sum.inl S) : f ∈ S := by
  classical
  unfold cls at h
  split_ifs at h with hex
  · cases h; exact hex.choose_spec.2

theorem eq_of_cls_eq_inr {f g : Sym2 V} (h : cls G f = Sum.inr g) : f = g := by
  classical
  unfold cls at h
  split_ifs at h with hex
  all_goals cases h
  all_goals rfl

theorem card_class_le_two (v : V) :
    ∀ a ∈ G.incidenceFinset v, #((G.incidenceFinset v).filter (cls G · = cls G a)) ≤ 2 := by
  intro a ha
  rcases hcls : cls G a with S | b
  · -- `a` lies on the cycle `S`: its class at `v` is `S`'s edges at `v`
    have hS : S ∈ cycleSets G := by
      have ha' := mem_of_cls_eq_inl hcls
      classical
      unfold cls at hcls
      split_ifs at hcls with hex
      · cases hcls; exact hex.choose_spec.1
    obtain ⟨u, c, hc, rfl⟩ := mem_cycleSets.mp hS
    calc #((G.incidenceFinset v).filter (cls G · = Sum.inl c.edges.toFinset))
        ≤ #((c.edges.filter (fun e ↦ v ∈ e)).toFinset) := by
          apply card_le_card
          intro x hx
          rw [mem_filter, mem_incidenceFinset] at hx
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨List.mem_toFinset.mp (mem_of_cls_eq_inl hx.2), by simpa using hx.1.2⟩
      _ ≤ (c.edges.filter (fun e ↦ v ∈ e)).length := List.toFinset_card_le _
      _ = c.edges.countP (fun e ↦ v ∈ e) := (List.countP_eq_length_filter ..).symm
      _ ≤ 2 := hc.countP_le_two v
  · -- `a` lies on no cycle: its class is `{a}`
    have : (G.incidenceFinset v).filter (cls G · = Sum.inr b) ⊆ {a} := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_singleton, eq_of_cls_eq_inr hx.2, eq_of_cls_eq_inr hcls]
    exact (card_le_card this).trans (by simp)

/-! ### Facts about cycles in a cactus -/

/-- At a cycle vertex of degree `≤ 2`, every edge is a cycle edge. -/
theorem mem_edges_of_degree_le_two {u a : V} {c : G.Walk u u} (hc : c.IsCycle)
    (ha : a ∈ c.support) (hdeg : G.degree a ≤ 2) {f : Sym2 V} (hf : f ∈ G.edgeSet) (haf : a ∈ f) :
    f ∈ c.edges := by
  obtain ⟨e₁, e₂, h₁, h₂, hne, ha₁, ha₂⟩ := hc.exists_two_edges ha
  have hinc : ({e₁, e₂} : Finset (Sym2 V)) = G.incidenceFinset a := by
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · simp only [mem_insert, mem_singleton] at hx
      rw [mem_incidenceFinset]
      rcases hx with rfl | rfl
      · exact ⟨c.edges_subset_edgeSet h₁, ha₁⟩
      · exact ⟨c.edges_subset_edgeSet h₂, ha₂⟩
    · rw [card_incidenceFinset_eq_degree, card_pair hne]; exact hdeg
  have : f ∈ G.incidenceFinset a := mem_incidenceFinset.mpr ⟨hf, haf⟩
  rw [← hinc] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact h₁
  · exact h₂

/-- In a connected graph, a cycle whose vertices all have degree `≤ 2` is the whole graph. -/
theorem cycle_is_everything (hconn : G.Connected) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hdeg : ∀ v ∈ c.support, G.degree v ≤ 2) : G.edgeFinset ∈ cycleSets G := by
  have hall : ∀ f ∈ G.edgeSet, f ∈ c.edges := by
    intro f hf
    induction f using Sym2.ind with
    | _ a b =>
    -- `a` is on the cycle: otherwise the walk from `a` to the cycle enters it off-cycle
    have ha : a ∈ c.support := by
      by_contra ha
      obtain ⟨p⟩ := hconn.preconnected a u
      obtain ⟨d, hd, hd₁, hd₂⟩ := p.exists_boundary_dart {x | x ∉ c.support} ha
        (by simp [Walk.start_mem_support])
      simp only [Set.mem_ofPred_eq, not_not] at hd₁ hd₂
      have := mem_edges_of_degree_le_two hc hd₂ (hdeg _ hd₂) (p.edges_subset_edgeSet
        (Walk.edge_mem_edges_of_mem_darts hd)) (Sym2.mem_mk_right d.fst d.snd)
      exact hd₁ (mem_support_of_mem_edge this (Sym2.mem_mk_left d.fst d.snd))
    exact mem_edges_of_degree_le_two hc ha (hdeg a ha) hf (Sym2.mem_mk_left a b)
  apply mem_cycleSets.mpr
  refine ⟨u, c, hc, ?_⟩
  ext f
  rw [List.mem_toFinset, mem_edgeFinset]
  exact ⟨fun h ↦ c.edges_subset_edgeSet h, hall f⟩

/-- A hanging cycle has a vertex of degree 2 (in fact two: both neighbours of its attachment). -/
theorem exists_degree_two {S : Finset (Sym2 V)} (hS : S ∈ cycleSets G) (hH : IsHanging G S) :
    ∃ u ∈ verts S, G.degree u = 2 := by
  obtain ⟨u₀, c, hc, rfl⟩ := mem_cycleSets.mp hS
  obtain ⟨v, hv⟩ := card_eq_one.mp hH
  have hvS : v ∈ verts c.edges.toFinset ∧ 3 ≤ G.degree v := by
    have : v ∈ ({v} : Finset V) := mem_singleton_self v
    rwa [← hv, mem_filter] at this
  have hvc := (mem_verts_cycle hc).mp hvS.1
  obtain ⟨e₁, -, h₁, -, -, hv₁, -⟩ := hc.exists_two_edges hvc
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  have hadj : G.Adj v w := c.edges_subset_edgeSet h₁
  have hwc : w ∈ c.support := mem_support_of_mem_edge h₁ (Sym2.mem_mk_right v w)
  refine ⟨w, (mem_verts_cycle hc).mpr hwc, ?_⟩
  have h2 := two_le_degree_of_cycle hc hwc
  by_contra hne
  have : w ∈ ({v} : Finset V) := by
    rw [← hv, mem_filter]; exact ⟨(mem_verts_cycle hc).mpr hwc, by omega⟩
  exact hadj.ne (mem_singleton.mp this).symm

/-! ### The pairings -/

/-- At a vertex of degree `≥ 3`: the free-break pairing, with cycles as classes. -/
noncomputable def pairAt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Sym2 V → Sym2 V → Prop := by
  classical exact
    if h : 3 ≤ G.degree v then
      (exists_pairing (G.incidenceFinset v) (cls G) (card_class_le_two v)
        (by rwa [card_incidenceFinset_eq_degree])).choose
    else fun _ _ ↦ False

theorem pairAt_spec {v : V} (h : 3 ≤ G.degree v) :
    IsPairing (G.incidenceFinset v) (cls G) (pairAt G v) ∧
      #(unpaired (G.incidenceFinset v) (pairAt G v)) ≤ G.degree v % 2 := by
  classical
  have hspec := (exists_pairing (G.incidenceFinset v) (cls G) (card_class_le_two v)
    (by rwa [card_incidenceFinset_eq_degree])).choose_spec
  unfold pairAt
  rw [dif_pos h]
  refine ⟨hspec.1, ?_⟩
  calc _ ≤ #(G.incidenceFinset v) % 2 := hspec.2
    _ = G.degree v % 2 := by rw [card_incidenceFinset_eq_degree]

/-- The cactus pairings, given one chosen degree-2 vertex per hanging cycle (the set `U`). -/
noncomputable def cactusT (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Transitions G where
  r v a b := (3 ≤ G.degree v ∧ pairAt G v a b) ∨
    (G.degree v = 2 ∧ v ∉ U ∧ a ≠ b ∧ a ∈ G.incidenceSet v ∧ b ∈ G.incidenceSet v)
  symm := by
    rintro v a b (⟨h3, h⟩ | ⟨h2, hU, hne, ha, hb⟩)
    · exact Or.inl ⟨h3, (pairAt_spec h3).1.1 a b h⟩
    · exact Or.inr ⟨h2, hU, hne.symm, hb, ha⟩
  inc := by
    rintro v a b (⟨h3, h⟩ | ⟨h2, hU, hne, ha, hb⟩)
    · exact mem_incidenceFinset.mp ((pairAt_spec h3).1.2.1 a b h).1
    · exact ha
  ne := by
    rintro v a b (⟨h3, h⟩ | ⟨h2, hU, hne, ha, hb⟩)
    · exact fun hab ↦ ((pairAt_spec h3).1.2.1 a b h).2 (hab ▸ rfl)
    · exact hne
  uniq := by
    rintro v a b c (⟨h3, h⟩ | ⟨h2, hU, hne, ha, hb⟩) (⟨h3', h'⟩ | ⟨h2', hU', hne', ha', hc⟩)
    · exact (pairAt_spec h3).1.2.2 a b c h h'
    · omega
    · omega
    · by_contra hbc
      have := card_le_card (s := {a, b, c}) (t := G.incidenceFinset v) (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_incidenceFinset]
        rcases hx with rfl | rfl | rfl <;> assumption)
      rw [card_insert_of_notMem (by simp [hne, hne']), card_pair hbc,
        card_incidenceFinset_eq_degree] at this
      omega

/-! ### Every cycle has two breaks -/

theorem break_of_three (hG : IsCactus G) (U : Finset V) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {v : V} (h3 : 3 ≤ G.degree v) : (cactusT G U).IsBreak c v := by
  rintro ⟨e₁, h₁, e₂, h₂, -, -, -, ⟨-, h⟩ | ⟨h2, -⟩⟩
  · have hS : c.edges.toFinset ∈ cycleSets G := mem_cycleSets.mpr ⟨u, c, hc, rfl⟩
    have := ((pairAt_spec h3).1.2.1 e₁ e₂ h).2
    rw [cls_of_mem hG hS (List.mem_toFinset.mpr h₁),
      cls_of_mem hG hS (List.mem_toFinset.mpr h₂)] at this
    exact this rfl
  · omega

theorem break_of_mem (U : Finset V) {u : V} {c : G.Walk u u} {v : V} (hv : v ∈ U)
    (h2 : G.degree v = 2) : (cactusT G U).IsBreak c v := by
  rintro ⟨e₁, -, e₂, -, -, -, -, ⟨h3, -⟩ | ⟨-, hU, -⟩⟩
  · omega
  · exact hU hv

theorem twoBreaks (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) (U : Finset V)
    (hU : ∀ S ∈ cycleSets G, IsHanging G S → ∃ u ∈ U, u ∈ verts S ∧ G.degree u = 2) :
    (cactusT G U).TwoBreaks := by
  intro u c hc
  by_cases h2 : ∃ v₁ ∈ c.support, ∃ v₂ ∈ c.support, v₁ ≠ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂
  · obtain ⟨v₁, h₁, v₂, h₂, hne', d₁, d₂⟩ := h2
    exact ⟨v₁, h₁, v₂, h₂, hne', break_of_three hG U hc d₁, break_of_three hG U hc d₂⟩
  push Not at h2
  by_cases h1 : ∃ v ∈ c.support, 3 ≤ G.degree v
  · -- exactly one vertex of degree `≥ 3`: the cycle hangs
    obtain ⟨v, hv, hv3⟩ := h1
    have hS : c.edges.toFinset ∈ cycleSets G := mem_cycleSets.mpr ⟨u, c, hc, rfl⟩
    have hH : IsHanging G c.edges.toFinset := by
      unfold IsHanging
      rw [card_eq_one]
      refine ⟨v, ?_⟩
      ext x
      rw [mem_filter, mem_singleton, mem_verts_cycle hc]
      constructor
      · rintro ⟨hx, hx3⟩
        by_contra hxv
        have := h2 v hv x hx (Ne.symm hxv) hv3
        omega
      · rintro rfl; exact ⟨hv, hv3⟩
    obtain ⟨w, hwU, hwS, hw2⟩ := hU _ hS hH
    have hwc := (mem_verts_cycle hc).mp hwS
    have hwv : w ≠ v := fun h ↦ by rw [h] at hw2; omega
    exact ⟨v, hv, w, hwc, hwv.symm, break_of_three hG U hc hv3, break_of_mem U hwU hw2⟩
  · -- no vertex of degree `≥ 3`: the cycle would be the whole graph
    push Not at h1
    exact absurd (cycle_is_everything hG.1 hc fun v hv ↦ by have := h1 v hv; omega) hne

/-! ### Counting unpaired ends -/

theorem card_freeAt_le (U : Finset V) (v : V) :
    #((cactusT G U).freeAt v) ≤ (if Odd (G.degree v) then 1 else 0) + (if v ∈ U then 2 else 0) := by
  classical
  have hsub : (cactusT G U).freeAt v ⊆ G.incidenceFinset v := by
    intro f hf
    exact mem_incidenceFinset.mpr ((cactusT G U).mem_freeAt.mp hf).1
  have hle := (card_le_card hsub).trans_eq (card_incidenceFinset_eq_degree G v)
  by_cases h3 : 3 ≤ G.degree v
  · -- the free-break pairing leaves `deg mod 2` edges
    have hfree : (cactusT G U).freeAt v ⊆ unpaired (G.incidenceFinset v) (pairAt G v) := by
      intro f hf
      obtain ⟨hfinc, hnot⟩ := (cactusT G U).mem_freeAt.mp hf
      exact mem_unpaired.mpr ⟨mem_incidenceFinset.mpr hfinc, fun g hg ↦ hnot g (Or.inl ⟨h3, hg⟩)⟩
    have := (card_le_card hfree).trans (pairAt_spec h3).2
    have hmod : G.degree v % 2 = if Odd (G.degree v) then 1 else 0 := by
      split_ifs with ho
      · exact Nat.odd_iff.mp ho
      · exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    split_ifs at hmod ⊢ <;> omega
  · by_cases h2 : G.degree v = 2
    · by_cases hvU : v ∈ U
      · simp only [hvU, if_true]; omega
      · -- both edges paired with each other
        have hempty : (cactusT G U).freeAt v = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro f hf
          obtain ⟨hfinc, hnot⟩ := (cactusT G U).mem_freeAt.mp hf
          have hcard : 1 < #(G.incidenceFinset v) := by rw [card_incidenceFinset_eq_degree]; omega
          obtain ⟨g, hg, hgf⟩ := exists_mem_ne hcard f
          exact hnot g (Or.inr ⟨h2, hvU, hgf.symm, hfinc, mem_incidenceFinset.mp hg⟩)
        rw [hempty, card_empty]; omega
    · -- degree `≤ 1`
      have : G.degree v ≤ 1 := by omega
      interval_cases hd : G.degree v
      · omega
      · simp only [odd_one, if_true]
        split_ifs <;> omega

theorem freeCount_le (U : Finset V) :
    (cactusT G U).freeCount ≤ oddCount G + 2 * #U := by
  classical
  calc (cactusT G U).freeCount
      ≤ ∑ v, ((if Odd (G.degree v) then 1 else 0) + (if v ∈ U then 2 else 0)) :=
        sum_le_sum fun v _ ↦ card_freeAt_le U v
    _ = oddCount G + 2 * #U := by
      rw [sum_add_distrib, sum_boole, oddCount]
      congr 1
      rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter, mul_comm]

/-! ### The upper bound and the theorem -/

/-- **Upper bound** (paper: "Upper bound"). -/
theorem pathNumber_le_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ oddCount G / 2 + hangingCount G := by
  classical
  rw [hangingCount_eq]
  set H := (cycleSets G).filter (IsHanging G) with hHdef
  have hpick : ∀ S : H, ∃ u ∈ verts S.1, G.degree u = 2 := fun S ↦
    exists_degree_two (mem_filter.mp S.2).1 (mem_filter.mp S.2).2
  let U : Finset V := H.attach.image fun S ↦ (hpick S).choose
  have hUcard : #U ≤ #H := card_image_le.trans (card_attach).le
  have hU : ∀ S ∈ cycleSets G, IsHanging G S → ∃ u ∈ U, u ∈ verts S ∧ G.degree u = 2 := by
    intro S hS hH
    have hSH : S ∈ H := mem_filter.mpr ⟨hS, hH⟩
    exact ⟨_, mem_image.mpr ⟨⟨S, hSH⟩, mem_attach _ _, rfl⟩, (hpick ⟨S, hSH⟩).choose_spec⟩
  have h1 := (cactusT G U).pathNumber_le (twoBreaks hG hne U hU)
  have h2 := freeCount_le (G := G) U
  omega

/-- **Cactus theorem.** For a cactus that is not a single cycle, `p = odd/2 + h`. -/
theorem pathNumber_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G = oddCount G / 2 + hangingCount G :=
  le_antisymm (pathNumber_le_cactus hG hne) (le_pathNumber hG)

/-! ### Corollary: cacti satisfy Gallai's bound -/

/-- The degree-2 vertices of a cycle set. -/
noncomputable def deg2 (S : Finset (Sym2 V)) : Finset V := by
  classical exact (verts S).filter fun u ↦ G.degree u = 2

/-- A hanging cycle has two degree-2 vertices: the two neighbours of its attachment. -/
theorem two_le_card_deg2 {S : Finset (Sym2 V)} (hS : S ∈ cycleSets G) (hH : IsHanging G S) :
    2 ≤ #(deg2 (G := G) S) := by
  classical
  obtain ⟨u₀, c, hc, rfl⟩ := mem_cycleSets.mp hS
  obtain ⟨v, hv⟩ := card_eq_one.mp hH
  have hvS : v ∈ verts c.edges.toFinset ∧ 3 ≤ G.degree v := by
    have : v ∈ ({v} : Finset V) := mem_singleton_self v
    rwa [← hv, mem_filter] at this
  have hvc := (mem_verts_cycle hc).mp hvS.1
  -- a neighbour of `v` on the cycle has degree 2
  have hnb : ∀ w, s(v, w) ∈ c.edges → w ∈ deg2 (G := G) c.edges.toFinset := by
    intro w hw
    have hadj : G.Adj v w := c.edges_subset_edgeSet hw
    have hwc : w ∈ c.support := mem_support_of_mem_edge hw (Sym2.mem_mk_right v w)
    unfold deg2
    rw [mem_filter]
    refine ⟨(mem_verts_cycle hc).mpr hwc, ?_⟩
    have h2 := two_le_degree_of_cycle hc hwc
    by_contra hne
    have : w ∈ ({v} : Finset V) := by
      rw [← hv, mem_filter]; exact ⟨(mem_verts_cycle hc).mpr hwc, by omega⟩
    exact hadj.ne (mem_singleton.mp this).symm
  obtain ⟨e₁, e₂, h₁, h₂, hne, hv₁, hv₂⟩ := hc.exists_two_edges hvc
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
  have hw : w₁ ≠ w₂ := fun h ↦ hne (h ▸ rfl)
  calc 2 = #({w₁, w₂} : Finset V) := (card_pair hw).symm
    _ ≤ _ := card_le_card fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hnb _ h₁
      · exact hnb _ h₂

/-- Different cycles of a cactus share no degree-2 vertex. -/
theorem disjoint_deg2 (hG : IsCactus G) {S T : Finset (Sym2 V)} (hS : S ∈ cycleSets G)
    (hT : T ∈ cycleSets G) (hST : S ≠ T) : Disjoint (deg2 (G := G) S) (deg2 (G := G) T) := by
  classical
  rw [Finset.disjoint_left]
  intro u huS huT
  unfold deg2 at huS huT
  rw [mem_filter] at huS huT
  apply hST
  refine hG.2 S hS T hT ?_
  obtain ⟨u₀, c, hc, rfl⟩ := mem_cycleSets.mp hS
  obtain ⟨e, heT, hue⟩ := mem_verts.mp huT.1
  have heG := mem_edgeSet_of_mem_cycleSet hT heT
  have := mem_edges_of_degree_le_two hc ((mem_verts_cycle hc).mp huS.1) huS.2.le heG hue
  exact ⟨e, mem_inter.mpr ⟨List.mem_toFinset.mpr this, heT⟩⟩

/-- `odd + 2h ≤ n` for a cactus. -/
theorem oddCount_add_two_mul_le (hG : IsCactus G) :
    oddCount G + 2 * hangingCount G ≤ Fintype.card V := by
  classical
  rw [hangingCount_eq]
  set H := (cycleSets G).filter (IsHanging G)
  set O : Finset V := {v | Odd (G.degree v)}
  set W := H.biUnion fun S ↦ deg2 (G := G) S
  have hW : #W = ∑ S ∈ H, #(deg2 (G := G) S) := by
    apply card_biUnion
    intro S hS T hT hST
    exact disjoint_deg2 hG (mem_filter.mp hS).1 (mem_filter.mp hT).1 hST
  have hW2 : 2 * #H ≤ #W := by
    rw [hW, card_eq_sum_ones, mul_sum, mul_one]
    exact sum_le_sum fun S hS ↦ two_le_card_deg2 (mem_filter.mp hS).1 (mem_filter.mp hS).2
  have hdisj : Disjoint O W := by
    rw [Finset.disjoint_left]
    intro x hxO hxW
    obtain ⟨S, -, hxS⟩ := mem_biUnion.mp hxW
    unfold deg2 at hxS
    rw [mem_filter] at hxS
    simp only [O, mem_filter, mem_univ, true_and, hxS.2] at hxO
    exact (Nat.not_odd_iff_even.mpr even_two) hxO
  have := card_union_of_disjoint hdisj
  have hle := card_le_univ (O ∪ W)
  have : oddCount G = #O := rfl
  omega

/-- **Corollary**: cacti satisfy Gallai's conjecture, in fact `p ≤ n/2`. -/
theorem pathNumber_cactus_le_half (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ Fintype.card V / 2 := by
  have h1 := pathNumber_cactus hG hne
  have h2 := oddCount_add_two_mul_le hG
  omega

end Gallai
