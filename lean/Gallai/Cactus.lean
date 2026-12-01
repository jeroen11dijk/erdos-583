import Gallai.Cycles

/-!
# The cactus theorem

Vault: `Areas/Algorithmics/Graph theory/Proofs/Cactus theorem.md` (the paper proof this
file follows; section names below match it).

For a cactus `G` that is not a single cycle, `p(G) = odd(G) / 2 + h(G)`, where `h` counts the
*hanging* cycles: cycles with exactly one vertex of degree `≥ 3`.

Status: definitions and statements only. Proofs are `sorry`; see `ROADMAP.md`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `S` is the edge set of some cycle of `G`. -/
def IsCycleSet (S : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edges.toFinset = S

/-- The edge sets of all cycles of `G`. -/
noncomputable def cycleSets : Finset (Finset (Sym2 V)) := by
  classical exact G.edgeFinset.powerset.filter (IsCycleSet G)

/-- A **cactus**: connected, and two cycles that share an edge are the same cycle. -/
def IsCactus : Prop :=
  G.Connected ∧ ∀ S ∈ cycleSets G, ∀ T ∈ cycleSets G, (S ∩ T).Nonempty → S = T

/-- The vertices touched by a set of edges. -/
def verts (S : Finset (Sym2 V)) : Finset V := {v | ∃ e ∈ S, v ∈ e}

/-- A cycle is **hanging** if exactly one of its vertices has degree `≥ 3` in `G`. -/
def IsHanging (S : Finset (Sym2 V)) : Prop := #{v ∈ verts S | 3 ≤ G.degree v} = 1

/-- `h(G)`: the number of hanging cycles. -/
noncomputable def hangingCount : ℕ := by
  classical exact #((cycleSets G).filter (IsHanging G))

variable {G}

/-! ## Basic facts about cycle sets -/

theorem mem_cycleSets {S : Finset (Sym2 V)} : S ∈ cycleSets G ↔ IsCycleSet G S := by
  classical
  unfold cycleSets
  rw [mem_filter, mem_powerset]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨u, c, -, rfl⟩ := h
  intro e he
  exact mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))

theorem mem_edgeSet_of_mem_cycleSet {S : Finset (Sym2 V)} (hS : S ∈ cycleSets G) {e : Sym2 V}
    (he : e ∈ S) : e ∈ G.edgeSet := by
  obtain ⟨u, c, -, rfl⟩ := mem_cycleSets.mp hS
  exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)

theorem mem_verts {S : Finset (Sym2 V)} {x : V} : x ∈ verts S ↔ ∃ e ∈ S, x ∈ e := by
  simp [verts]

theorem mem_verts_cycle {u x : V} {c : G.Walk u u} (hc : c.IsCycle) :
    x ∈ verts c.edges.toFinset ↔ x ∈ c.support := by
  rw [mem_verts]
  constructor
  · rintro ⟨e, he, hx⟩
    exact mem_support_of_mem_edge (List.mem_toFinset.mp he) hx
  · intro hx
    obtain ⟨e, -, he, -, -, hxe, -⟩ := hc.exists_two_edges hx
    exact ⟨e, List.mem_toFinset.mpr he, hxe⟩

theorem two_le_degree_of_cycle {u x : V} {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) :
    2 ≤ G.degree x := by
  obtain ⟨e₁, e₂, h₁, h₂, hne, hx₁, hx₂⟩ := hc.exists_two_edges hx
  rw [← card_incidenceFinset_eq_degree, ← card_pair hne]
  refine card_le_card fun e he ↦ ?_
  simp only [mem_insert, mem_singleton] at he
  rw [mem_incidenceFinset]
  rcases he with rfl | rfl
  · exact ⟨c.edges_subset_edgeSet h₁, hx₁⟩
  · exact ⟨c.edges_subset_edgeSet h₂, hx₂⟩

/-! ## Lower bound -/

/-- If a path has an edge at a vertex `y` of degree `≤ 2` and doesn't end there, it contains
every edge at `y`. -/
theorem mem_of_degree_le_two (P : GPath G) {y : V} (hdeg : G.degree y ≤ 2)
    (heven : (P.walk.edges.countP fun e ↦ y ∈ e) % 2 = 0) {e e' : Sym2 V}
    (he : e ∈ P.walk.edges) (hye : y ∈ e) (he' : e' ∈ G.edgeSet) (hye' : y ∈ e') :
    e' ∈ P.walk.edges := by
  have hpos : 0 < P.walk.edges.countP fun e ↦ y ∈ e :=
    List.countP_pos_iff.mpr ⟨e, he, by simpa using hye⟩
  have hnd := P.isPath.isTrail.edges_nodup
  set F := (P.walk.edges.filter fun e ↦ y ∈ e).toFinset with hF
  have hFsub : F ⊆ G.incidenceFinset y := by
    intro f hf
    rw [hF, List.mem_toFinset, List.mem_filter] at hf
    rw [mem_incidenceFinset]
    exact ⟨P.walk.edges_subset_edgeSet hf.1, by simpa using hf.2⟩
  have hFcard : F.card = P.walk.edges.countP fun e ↦ y ∈ e := by
    rw [hF, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]
  have heq : F = G.incidenceFinset y :=
    eq_of_subset_of_card_le hFsub (by rw [card_incidenceFinset_eq_degree]; omega)
  have : e' ∈ F := by rw [heq, mem_incidenceFinset]; exact ⟨he', hye'⟩
  rw [hF, List.mem_toFinset, List.mem_filter] at this
  exact this.1

/-- Walking along a path `q` whose inner vertices force continuation, a decomposition path
that contains an edge at the start of `q` contains every edge of `q`. -/
theorem edges_subset_of_forced (P : GPath G) {a b : V} (q : G.Walk a b) (hq : q.IsPath)
    (good : ∀ y ∈ q.support, y ≠ b → ∀ e e', e ∈ P.walk.edges → y ∈ e → e' ∈ G.edgeSet →
      y ∈ e' → e' ∈ P.walk.edges) :
    ∀ e, e ∈ P.walk.edges → a ∈ e → ∀ e' ∈ q.edges, e' ∈ P.walk.edges := by
  induction q with
  | nil => simp
  | @cons a y b h q' ih =>
    intro e he hae
    rw [Walk.cons_isPath_iff] at hq
    have hab : a ≠ b := fun hab ↦ hq.2 (hab ▸ q'.end_mem_support)
    have h1 : s(a, y) ∈ P.walk.edges :=
      good a (by simp) hab e s(a, y) he hae h (Sym2.mem_mk_left a y)
    intro e' he'
    rw [Walk.edges_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact h1
    · exact ih hq.1 (fun z hz hzb ↦ good z (by simp [hz]) hzb) _ h1 (Sym2.mem_mk_right a y) e' he'

/-- **Step 2 of the lower bound.** A hanging cycle has a degree-2 vertex where at least two
paths end. -/
theorem exists_two_ends (D : PathDecomposition G) {S : Finset (Sym2 V)} (hS : S ∈ cycleSets G)
    (hH : IsHanging G S) : ∃ y ∈ verts S, G.degree y = 2 ∧ 2 ≤ D.ends y := by
  obtain ⟨u, c, hc, rfl⟩ := mem_cycleSets.mp hS
  obtain ⟨v, hv⟩ := card_eq_one.mp hH
  have hvS : v ∈ verts c.edges.toFinset ∧ 3 ≤ G.degree v := by
    have : v ∈ ({v} : Finset V) := mem_singleton_self v
    rwa [← hv, mem_filter] at this
  have hvc : v ∈ c.support := (mem_verts_cycle hc).mp hvS.1
  have hother : ∀ y ∈ c.support, y ≠ v → G.degree y = 2 := by
    intro y hy hyv
    have h2 := two_le_degree_of_cycle hc hy
    by_contra hne
    have : y ∈ ({v} : Finset V) := by
      rw [← hv, mem_filter]; exact ⟨(mem_verts_cycle hc).mpr hy, by omega⟩
    exact hyv (mem_singleton.mp this)
  by_contra hcon
  push Not at hcon
  -- no path ends at a degree-2 vertex of the cycle
  have hzero : ∀ y ∈ c.support, y ≠ v → ∀ P ∈ D.paths,
      (P.walk.edges.countP fun e ↦ y ∈ e) % 2 = 0 := by
    intro y hy hyv P hP
    have hd := hother y hy hyv
    have hlt := hcon y ((mem_verts_cycle hc).mpr hy) hd
    have hmod := D.ends_mod_two y
    have h0 : D.ends y = 0 := by rw [hd] at hmod; omega
    have hnot : y ∉ D.endList := fun hm ↦ (List.count_pos_iff.mpr hm).ne' h0
    rw [D.mem_endList_iff] at hnot
    have hpar := P.isPath.isTrail.even_countP_edges_iff y
    rw [Nat.even_iff] at hpar
    exact hpar.mpr fun hst ↦
      ⟨fun h ↦ hnot ⟨P, hP, hst, Or.inl h⟩, fun h ↦ hnot ⟨P, hP, hst, Or.inr h⟩⟩
  -- the cycle, started at `v`
  obtain ⟨c', hc', hmem, hsupp⟩ : ∃ c' : G.Walk v v, c'.IsCycle ∧
      (∀ e, e ∈ c'.edges → e ∈ c.edges) ∧ (∀ y, y ∈ c'.support → y ∈ c.support) :=
    ⟨c.rotate v hvc, (Walk.isCycle_rotate hvc).mpr hc,
      fun e he ↦ (c.rotate_edges v hvc).perm.mem_iff.mp he,
      fun y hy ↦ (c.mem_support_rotate_iff v hvc).mp hy⟩
  cases c' with
  | nil => exact Walk.IsCycle.not_of_nil hc'
  | @cons _ w _ h p =>
    have hp := ((Walk.cons_isCycle_iff p h).mp hc').1
    obtain ⟨P, hP, hePs⟩ := D.covers s(v, w) h
    have hall := edges_subset_of_forced P p hp (fun y hy hyv e e' he hye he' hye' ↦ by
        have hyc : y ∈ c.support := hsupp y (by simp [hy])
        exact mem_of_degree_le_two P (hother y hyc hyv).le (hzero y hyc hyv P hP)
          he hye he' hye')
      s(v, w) hePs (Sym2.mem_mk_right v w)
    refine P.isPath.not_contains_cycle hc' fun e he ↦ ?_
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hePs
    · exact hall e he

theorem hangingCount_eq [DecidablePred (IsHanging G)] :
    hangingCount G = #((cycleSets G).filter (IsHanging G)) := by
  unfold hangingCount
  convert rfl

/-- **Lower bound** (paper: "Lower bound", steps 1–3): each odd vertex is a path end, and each
hanging cycle forces two ends on its own degree-2 vertices. The cactus hypothesis is used only
to see that different hanging cycles get different vertices. -/
theorem le_pathNumber (hG : IsCactus G) : oddCount G / 2 + hangingCount G ≤ pathNumber G := by
  classical
  obtain ⟨D, hD⟩ := pathNumber_spec (G := G)
  suffices h : oddCount G + 2 * hangingCount G ≤ 2 * D.paths.length by omega
  rw [hangingCount_eq]
  set H := (cycleSets G).filter (IsHanging G) with hHdef
  have hlen := D.endList_length_le
  rcases isEmpty_or_nonempty V with hV | hV
  · have : H = ∅ := by
      ext S
      simp only [notMem_empty, iff_false]
      intro hS
      obtain ⟨u, -, -, -⟩ := mem_cycleSets.mp (mem_filter.mp hS).1
      exact hV.false u
    rw [this, card_empty]
    have := D.card_odd_le
    omega
  have hex : ∀ S ∈ H, ∃ y ∈ verts S, G.degree y = 2 ∧ 2 ≤ D.ends y := fun S hS ↦
    exists_two_ends D (mem_filter.mp hS).1 (mem_filter.mp hS).2
  choose! f hf using hex
  -- different hanging cycles get different vertices
  have hinj : Set.InjOn f H := by
    intro S hS T hT hST
    have hSc := (mem_filter.mp hS).1
    have hTc := (mem_filter.mp hT).1
    obtain ⟨hyS, hdeg, -⟩ := hf S hS
    obtain ⟨hyT, -, -⟩ := hf T hT
    rw [← hST] at hyT
    refine hG.2 S hSc T hTc ?_
    obtain ⟨u, c, hc, rfl⟩ := mem_cycleSets.mp hSc
    obtain ⟨e₁, e₂, h₁, h₂, hne, hy₁, hy₂⟩ := hc.exists_two_edges ((mem_verts_cycle hc).mp hyS)
    obtain ⟨e, heT, hye⟩ := mem_verts.mp hyT
    have hinc : ({e₁, e₂} : Finset (Sym2 V)) = G.incidenceFinset (f c.edges.toFinset) := by
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · simp only [mem_insert, mem_singleton] at hx
        rw [mem_incidenceFinset]
        rcases hx with rfl | rfl
        · exact ⟨c.edges_subset_edgeSet h₁, hy₁⟩
        · exact ⟨c.edges_subset_edgeSet h₂, hy₂⟩
      · rw [card_incidenceFinset_eq_degree, hdeg, card_pair hne]
    have heinc : e ∈ G.incidenceFinset (f c.edges.toFinset) := by
      rw [mem_incidenceFinset]; exact ⟨mem_edgeSet_of_mem_cycleSet hTc heT, hye⟩
    rw [← hinc] at heinc
    simp only [mem_insert, mem_singleton] at heinc
    refine ⟨e, mem_inter.mpr ⟨?_, heT⟩⟩
    rcases heinc with rfl | rfl
    · exact List.mem_toFinset.mpr h₁
    · exact List.mem_toFinset.mpr h₂
  set U := H.image f
  have hU : #U = #H := card_image_of_injOn hinj
  set O : Finset V := {v | Odd (G.degree v)}
  have hdisj : Disjoint O U := by
    rw [Finset.disjoint_left]
    intro x hxO hxU
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hxU
    simp only [O, mem_filter, mem_univ, true_and] at hxO
    rw [(hf S hS).2.1] at hxO
    exact (Nat.not_odd_iff_even.mpr even_two) hxO
  have hO : #O ≤ ∑ x ∈ O, D.ends x := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x hx ↦ ?_
    simp only [O, mem_filter, mem_univ, true_and] at hx
    obtain ⟨P, hP, hst, hxP⟩ := D.exists_end_of_odd hx
    exact List.count_pos_iff.mpr ((D.mem_endList_iff x).mpr ⟨P, hP, hst, hxP⟩)
  have hUs : 2 * #U ≤ ∑ x ∈ U, D.ends x := by
    rw [card_eq_sum_ones, mul_sum, mul_one]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    exact (hf S hS).2.2
  have hall : ∑ x ∈ O ∪ U, D.ends x ≤ ∑ x, D.ends x := sum_le_sum_of_subset (subset_univ _)
  rw [sum_union hdisj, D.sum_ends] at hall
  have : oddCount G = #O := rfl
  omega

/-! ## Upper bound -/

/-- **Upper bound** (paper: "Upper bound"): the free-break construction. -/
theorem pathNumber_le_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ oddCount G / 2 + hangingCount G := by
  sorry

/-- **Cactus theorem.** -/
theorem pathNumber_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G = oddCount G / 2 + hangingCount G :=
  le_antisymm (pathNumber_le_cactus hG hne) (le_pathNumber hG)

/-- **Corollary**: cacti satisfy Gallai's bound `p ≤ ⌈n/2⌉` (in fact `p ≤ n/2`). -/
theorem pathNumber_cactus_le_half (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ Fintype.card V / 2 := by
  sorry

end Gallai
