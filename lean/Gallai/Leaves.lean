import Gallai.BlockBound

/-!
# Pendant leaves at a vertex

Hang `L ≥ deg_B v` pendant leaves at a vertex `v` of `B` (a star `S` at `v` whose other vertices
lie outside `B`). Then

    p(B ⊔ S) = ⌈(oi + L) / 2⌉ + c_v(B),

where `oi` counts the odd-degree vertices of `B` other than `v` and `c_v(B) = rootedCost B {v}`.
So the rooted cost is what the leaves see: with `oi + L` odd, the bound `c_v(B) ≤ ⌊e_in / 2⌋`
(`583/explore/rooted_gallai.py`) is the `⌊n/2⌋` form of Bonamy and Perrett for `B ⊔ S`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Transitions

variable {G : SimpleGraph V} [DecidableRel G.Adj] (T : Transitions G)

/-- The number of unpaired ends is even. -/
theorem freeCount_even : Even T.freeCount := by
  have h : ∀ x, ∃ k, G.degree x = #(T.freeAt x) + 2 * k := T.card_freeAt_add_even
  choose k hk using h
  have hs := G.sum_degrees_eq_twice_card_edges
  have : ∑ x, G.degree x = T.freeCount + 2 * ∑ x, k x := by
    unfold freeCount
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ hk x
  refine ⟨#G.edgeFinset - ∑ x, k x, ?_⟩
  omega

/-- Unpaired ends with one root `v`: those at `v`, one per odd vertex elsewhere, and the
excess. -/
theorem freeCount_eq_root (v : V) :
    T.freeCount = #(T.freeAt v) + #{x ∈ univ \ {v} | Odd (G.degree x)} + T.excess {v} := by
  classical
  unfold freeCount excess
  rw [← add_sum_erase _ _ (mem_univ v), card_filter, add_assoc, ← sum_add_distrib]
  have he : univ.erase v = univ \ {v} := by ext; simp
  rw [he]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  obtain ⟨k, hk⟩ := T.card_freeAt_add_even x
  rcases Nat.even_or_odd (G.degree x) with h | h
  · have := Nat.even_iff.mp h
    simp only [Nat.not_odd_iff_even.mpr h, ite_false]
    omega
  · have := Nat.odd_iff.mp h
    simp only [h, ite_true]
    omega

end Transitions

/-! ### Stars -/

section Star

variable {S : SimpleGraph V} [DecidableRel S.Adj] {v : V}

/-- `S` is a star at `v`: every edge contains `v`. -/
def IsStar (S : SimpleGraph V) (v : V) : Prop := ∀ ⦃x y⦄, S.Adj x y → x = v ∨ y = v

variable (hst : IsStar S v)
include hst

theorem IsStar.degree_le_one {x : V} (hx : x ≠ v) : S.degree x ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card (t := {v}) fun y hy ↦ ?_).trans (card_singleton v).le
  rcases hst ((mem_neighborFinset _ _ _).mp hy) with h | h
  · exact absurd h hx
  · exact mem_singleton.mpr h

theorem IsStar.card_freeAt (T : Transitions S) {x : V} (hx : x ≠ v) :
    #(T.freeAt x) = S.degree x := by
  obtain ⟨k, hk⟩ := T.card_freeAt_add_even x
  have := hst.degree_le_one hx
  omega

theorem IsStar.sum_degree : ∑ x ∈ univ \ {v}, S.degree x = S.degree v := by
  have hs := S.sum_degrees_eq_twice_card_edges
  have hv : S.degree v = #S.edgeFinset := by
    rw [← card_incidenceFinset_eq_degree]
    congr 1
    ext e
    rw [mem_incidenceFinset, mem_edgeFinset]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    induction e using Sym2.ind with
    | h x y =>
      rcases hst (S.mem_edgeSet.mp h) with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
  have he : univ.erase v = univ \ {v} := by ext; simp
  rw [← add_sum_erase _ _ (mem_univ v), he] at hs
  omega

theorem IsStar.freeCount (T : Transitions S) : T.freeCount = #(T.freeAt v) + S.degree v := by
  unfold Transitions.freeCount
  rw [← add_sum_erase _ _ (mem_univ v), ← hst.sum_degree]
  have he : univ.erase v = univ \ {v} := by ext; simp
  rw [he]
  congr 1
  exact sum_congr rfl fun x hx ↦ hst.card_freeAt T (by simpa using hx)

/-- A star has no cycles, so every pairing of it has two breaks on every cycle. -/
theorem IsStar.twoBreaks (T : Transitions S) : T.TwoBreaks := by
  intro u c hc
  exfalso
  have h3 := hc.three_le_length
  have hinj := hc.getVert_injOn
  have a0 := c.adj_getVert_succ (i := 0) (by omega)
  have a1 := c.adj_getVert_succ (i := 1) (by omega)
  have a2 := c.adj_getVert_succ (i := 2) (by omega)
  rw [c.getVert_zero] at a0
  have i12 : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by
    have := hinj (by simp; omega) (by simp; omega) h; omega
  have i13 : c.getVert 1 ≠ c.getVert 3 := fun h ↦ by
    have := hinj (by simp; omega) (by simp; omega) h; omega
  have i2n : c.getVert 2 ≠ c.getVert c.length := fun h ↦ by
    have := hinj (by simp; omega) (by simp; omega) h
    -- length = 2 is impossible
    omega
  rw [c.getVert_length] at i2n
  rcases hst a1 with h1 | h2
  · rcases hst a2 with h2 | h3'
    · exact i12 (h1.trans h2.symm)
    · exact i13 (h1.trans h3'.symm)
  · rcases hst a0 with h0 | h1
    · exact i2n (h2.trans h0.symm)
    · exact i12 (h1.trans h2.symm)

end Star

/-! ### Pairing up the first `2k` edges at a vertex -/

namespace Transitions

variable {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) (k : ℕ)

/-- The edges at `v`, in some order. -/
noncomputable def edgesAt : List (Sym2 V) := (G.incidenceFinset v).toList

theorem edgesAt_nodup : (edgesAt (G := G) v).Nodup := nodup_toList _

theorem edgesAt_length : (edgesAt (G := G) v).length = G.degree v := by
  rw [edgesAt, length_toList, card_incidenceFinset_eq_degree]

/-- `e` and `f` are the `2i`-th and `(2i+1)`-th edges at `v`, in either order, for some `i < k`. -/
def PairUpR (e f : Sym2 V) : Prop :=
  ∃ i, ∃ h : 2 * i + 1 < (edgesAt (G := G) v).length, i < k ∧
    ((e = (edgesAt v)[2 * i] ∧ f = (edgesAt v)[2 * i + 1]) ∨
      (e = (edgesAt v)[2 * i + 1] ∧ f = (edgesAt v)[2 * i]))


theorem idx_eq {a b : ℕ} {ha : a < (edgesAt (G := G) v).length}
    {hb : b < (edgesAt (G := G) v).length}
    (h : (edgesAt (G := G) v)[a] = (edgesAt v)[b]) : a = b :=
  (edgesAt_nodup v).getElem_inj_iff.mp h

/-- Pair the first `2k` edges at `v` in consecutive pairs; nothing else is paired. -/
noncomputable def pairUp : Transitions G where
  r x e f := x = v ∧ PairUpR (G := G) v k e f
  symm := by
    rintro x e f ⟨hx, i, h, hi, h' | h'⟩
    · exact ⟨hx, i, h, hi, Or.inr ⟨h'.2, h'.1⟩⟩
    · exact ⟨hx, i, h, hi, Or.inl ⟨h'.2, h'.1⟩⟩
  inc := by
    rintro x e f ⟨rfl, i, h, hi, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;>
      exact mem_incidenceFinset.mp (mem_toList.mp (List.getElem_mem _))
  ne := by
    rintro x e f ⟨-, i, h, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> intro he <;>
      have := idx_eq v he <;> omega
  uniq := by
    rintro x e f g ⟨-, i, h, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨-, j, h', hj, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩ <;>
      have := idx_eq v he
    · have : i = j := by omega
      subst this; rfl
    · omega
    · omega
    · have : i = j := by omega
      subst this; rfl

/-- The paired edges at `v` are the first `2k`. -/
theorem pairUp_paired (hk : 2 * k ≤ G.degree v) (e : Sym2 V) :
    (e ∈ G.incidenceFinset v ∧ ∃ g, (pairUp (G := G) v k).r v e g) ↔
      e ∈ (edgesAt (G := G) v).take (2 * k) := by
  have hlen := edgesAt_length (G := G) v
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨-, g, -, i, h, hi, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨2 * i, by omega, rfl⟩
    · exact ⟨2 * i + 1, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨mem_toList.mp (List.getElem_mem _), ?_⟩
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact ⟨_, rfl, i, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, rfl, i, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩

/-- Pairing up `2k` edges at `v` leaves `deg v − 2k` of them unpaired. -/
theorem card_freeAt_pairUp (hk : 2 * k ≤ G.degree v) :
    #((pairUp (G := G) v k).freeAt v) = G.degree v - 2 * k := by
  classical
  have hlen := edgesAt_length (G := G) v
  have hP : (G.incidenceFinset v).filter (fun e ↦ ∃ g, (pairUp (G := G) v k).r v e g) =
      ((edgesAt (G := G) v).take (2 * k)).toFinset := by
    ext e
    rw [mem_filter, List.mem_toFinset]
    exact pairUp_paired v k hk e
  have hc : #(((edgesAt (G := G) v).take (2 * k)).toFinset) = 2 * k := by
    rw [List.toFinset_card_of_nodup ((edgesAt_nodup v).sublist (List.take_sublist _ _)),
      List.length_take]
    omega
  have hF : (G.incidenceFinset v).filter (fun f ↦ ¬ ∃ g, (pairUp (G := G) v k).r v f g) =
      (pairUp (G := G) v k).freeAt v := by
    ext f
    simp only [mem_filter, mem_incidenceFinset, mem_freeAt, not_exists]
    rfl
  have := card_filter_add_card_filter_not (s := G.incidenceFinset v)
    (fun f ↦ ∃ g, (pairUp (G := G) v k).r v f g)
  rw [hP, hF, hc, card_incidenceFinset_eq_degree] at this
  omega

end Transitions

/-! ### The theorem -/

/-- **Pendant leaves at a vertex.** If `S` is a star at `v` with at least `deg_B v` edges, meeting
`B` only at `v`, then `p(B ⊔ S) = ⌈(oi + L) / 2⌉ + c_v(B)`, with `L = deg_S v` and `oi` the
number of odd-degree vertices of `B` other than `v`. -/
theorem pathNumber_leaves {B S : SimpleGraph V} [DecidableRel B.Adj] [DecidableRel S.Adj]
    {v : V} (hS : Sep B S v) (hst : IsStar S v) (hL : B.degree v ≤ S.degree v) :
    pathNumber (B ⊔ S) =
      (#{x ∈ univ \ {v} | Odd (B.degree x)} + S.degree v + 1) / 2 + rootedCost B {v} := by
  obtain ⟨⟨TB, TS, hTB, -, hk⟩, hmin⟩ := Glue.pathNumber_glue v hS
  set oi := #{x ∈ univ \ {v} | Odd (B.degree x)}
  set L := S.degree v with hLdef
  apply le_antisymm
  · obtain ⟨TB', hTB', hc⟩ := rootedCost_spec B {v}
    have e1 := TB'.freeCount_eq_root v
    obtain ⟨a, ha⟩ := TB'.excess_even {v}
    have htB := TB'.card_freeAt_le_degree v
    set tB := #(TB'.freeAt v)
    set s := if (tB + L) % 2 = 0 then tB else tB + 1 with hsdef
    have hs1 : s ≤ L ∧ (L - s) % 2 = 0 ∧ s ≤ tB + 1 ∧ tB ≤ s := by
      rw [hsdef]; split_ifs <;> omega
    set k := (L - s) / 2 with hkdef
    have hk2 : 2 * k ≤ S.degree v := by omega
    have hfS := Transitions.card_freeAt_pairUp (G := S) v k hk2
    have hfc := hst.freeCount (Transitions.pairUp (G := S) v k)
    have := hmin ⟨TB', Transitions.pairUp (G := S) v k, hTB', hst.twoBreaks _, rfl⟩
    omega
  · rw [← hk]
    have e1 := TB.freeCount_eq_root v
    obtain ⟨a, ha⟩ := TB.excess_even {v}
    obtain ⟨b, hb⟩ := TB.freeCount_even
    have hc := rootedCost_le (U := {v}) hTB
    have hfc := hst.freeCount TS
    obtain ⟨m, hm⟩ := TS.card_freeAt_add_even v
    omega

end Gallai
