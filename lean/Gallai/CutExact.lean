import Gallai.Leaves

/-!
# When a cut vertex costs nothing extra

`G = B ⊔ R` with `Sep B R v`. The block lower bound (`Sep.pathNumber_ge`) says
`p(G) ≥ odd(G)/2 + c_v(B) + c_v(R)`. Here: exactly when equality holds.

The **demand** `D_v(B)` is the least number of unpaired ends at `v` over the pairings of `B` that
reach the rooted cost `c_v(B)`. Unpairing a pair at `v` keeps two breaks on every cycle and
changes nothing elsewhere (`Transitions.unpair`), so any number of ends between `D_v(B)` and
`deg_B v` (of the right parity) is reachable at cost `c_v(B)`. With `ε = [deg_G v odd]`:

    p(G) = odd(G)/2 + c_v(B) + c_v(R)   ↔   D_v(B) ≤ deg_R v + ε  ∧  D_v(R) ≤ deg_B v + ε.

Checked first on all 9,928 cut-vertex splits of the outerplanar graphs with n ≤ 9
(`583/explore/BLOCKS.md`).
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Transitions

variable {G : SimpleGraph V} [DecidableRel G.Adj] (T : Transitions G) (v : V)

/-- Drop the pair at `v` that contains `e`. -/
def unpair (e : Sym2 V) : Transitions G where
  r x a b := T.r x a b ∧ ¬ (x = v ∧ (a = e ∨ b = e))
  symm := fun ⟨h, hn⟩ ↦ ⟨T.symm h, fun ⟨hx, h'⟩ ↦ hn ⟨hx, h'.symm⟩⟩
  inc := fun h ↦ T.inc h.1
  ne := fun h ↦ T.ne h.1
  uniq := fun h h' ↦ T.uniq h.1 h'.1

variable {T}

theorem TwoBreaks.unpair (hT : T.TwoBreaks) (e : Sym2 V) : (T.unpair v e).TwoBreaks := by
  intro u c hc
  obtain ⟨v₁, h₁, v₂, h₂, hne, hb₁, hb₂⟩ := hT u c hc
  refine ⟨v₁, h₁, v₂, h₂, hne, ?_, ?_⟩
  · rintro ⟨e₁, he₁, e₂, he₂, hne', ha, hb, hr⟩
    exact hb₁ ⟨e₁, he₁, e₂, he₂, hne', ha, hb, hr.1⟩
  · rintro ⟨e₁, he₁, e₂, he₂, hne', ha, hb, hr⟩
    exact hb₂ ⟨e₁, he₁, e₂, he₂, hne', ha, hb, hr.1⟩

variable (T)

theorem freeAt_unpair_of_ne (e : Sym2 V) {x : V} (hx : x ≠ v) :
    (T.unpair v e).freeAt x = T.freeAt x := by
  ext f
  rw [mem_freeAt, mem_freeAt]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  change ¬ (T.r x f g ∧ ¬ (x = v ∧ _)) ↔ _
  simp [hx]

theorem card_freeAt_unpair {e g : Sym2 V} (h : T.r v e g) :
    #((T.unpair v e).freeAt v) = #(T.freeAt v) + 2 := by
  have heg : e ≠ g := T.ne h
  have he : e ∉ T.freeAt v := T.not_mem_freeAt_of_pair h
  have hg : g ∉ T.freeAt v := T.not_mem_freeAt_of_pair (T.symm h)
  have hset : (T.unpair v e).freeAt v = insert e (insert g (T.freeAt v)) := by
    ext f
    rw [mem_freeAt, mem_insert, mem_insert, mem_freeAt]
    change ((f ∈ G.edgeSet ∧ v ∈ f) ∧ ∀ k, ¬ (T.r v f k ∧ ¬ (v = v ∧ (f = e ∨ k = e)))) ↔ _
    constructor
    · rintro ⟨hf, hfree⟩
      by_cases hfe : f = e
      · exact Or.inl hfe
      by_cases hfg : f = g
      · exact Or.inr (Or.inl hfg)
      refine Or.inr (Or.inr ⟨hf, fun k hk ↦ hfree k ⟨hk, ?_⟩⟩)
      rintro ⟨-, rfl | rfl⟩
      · exact hfe rfl
      · exact hfg (T.uniq (T.symm hk) h)
    · rintro (rfl | rfl | ⟨hf, hfree⟩)
      · exact ⟨T.inc h, fun k hk ↦ hk.2 ⟨rfl, Or.inl rfl⟩⟩
      · refine ⟨T.inc (T.symm h), fun k hk ↦ hk.2 ⟨rfl, Or.inr ?_⟩⟩
        exact T.uniq hk.1 (T.symm h)
      · exact ⟨hf, fun k hk ↦ hfree k hk.1⟩
  rw [hset, card_insert_of_notMem, card_insert_of_notMem hg]
  rw [mem_insert, not_or]
  exact ⟨heg, he⟩

/-- **Raising the ends at `v`.** Unpairing `j` pairs at `v` keeps two breaks per cycle, adds `2j`
unpaired ends at `v` and changes nothing elsewhere. -/
theorem exists_raise (hT : T.TwoBreaks) (j : ℕ) (hj : #(T.freeAt v) + 2 * j ≤ G.degree v) :
    ∃ T' : Transitions G, T'.TwoBreaks ∧ #(T'.freeAt v) = #(T.freeAt v) + 2 * j ∧
      ∀ x, x ≠ v → T'.freeAt x = T.freeAt x := by
  induction j with
  | zero => exact ⟨T, hT, rfl, fun _ _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨T', hT', hc, hx⟩ := ih (by omega)
    have hlt : #(T'.freeAt v) < #(G.incidenceFinset v) := by
      rw [card_incidenceFinset_eq_degree]; omega
    obtain ⟨e, he, hef⟩ := exists_mem_notMem_of_card_lt_card hlt
    have : ∃ g, T'.r v e g := by
      by_contra hne
      push Not at hne
      exact hef ((T'.mem_freeAt).mpr ⟨mem_incidenceFinset.mp he, hne⟩)
    obtain ⟨g, hg⟩ := this
    refine ⟨T'.unpair v e, hT'.unpair v e, ?_, fun x hxv ↦ ?_⟩
    · rw [T'.card_freeAt_unpair v hg, hc]; omega
    · rw [T'.freeAt_unpair_of_ne v e hxv, hx x hxv]

theorem excess_congr {T' : Transitions G} (h : ∀ x, x ≠ v → T'.freeAt x = T.freeAt x) :
    T'.excess {v} = T.excess {v} := by
  unfold excess
  refine sum_congr rfl fun x hx ↦ ?_
  rw [h x (by simpa using hx)]

end Transitions

/-- The **demand** at `v`: the least number of unpaired ends at `v` over the pairings with two
breaks that reach the rooted cost `c_v(H)`. -/
noncomputable def demand (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : ℕ :=
  sInf {t | ∃ T : Transitions H, T.TwoBreaks ∧ T.excess {v} / 2 = rootedCost H {v} ∧
    #(T.freeAt v) = t}

theorem demand_spec (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    ∃ T : Transitions H, T.TwoBreaks ∧ T.excess {v} / 2 = rootedCost H {v} ∧
      #(T.freeAt v) = demand H v := by
  obtain ⟨T, hT, hc⟩ := rootedCost_spec H {v}
  exact Nat.sInf_mem (s := {t | ∃ T : Transitions H, T.TwoBreaks ∧
    T.excess {v} / 2 = rootedCost H {v} ∧ #(T.freeAt v) = t}) ⟨_, T, hT, hc, rfl⟩

theorem demand_le {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} {T : Transitions H}
    (hT : T.TwoBreaks) (hc : T.excess {v} / 2 = rootedCost H {v}) : demand H v ≤ #(T.freeAt v) :=
  Nat.sInf_le ⟨T, hT, hc, rfl⟩

/-- Counting odd vertices as a sum of degrees mod 2. -/
theorem card_odd_eq_sum {G : SimpleGraph V} [DecidableRel G.Adj] (s : Finset V) :
    #{x ∈ s | Odd (G.degree x)} = ∑ x ∈ s, G.degree x % 2 := by
  rw [card_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases Nat.even_or_odd (G.degree x) with h | h
  · simp [Nat.not_odd_iff_even.mpr h, Nat.even_iff.mp h]
  · simp [h, Nat.odd_iff.mp h]

namespace Sep

variable {B R : SimpleGraph V} {v : V} (hS : Sep B R v) [DecidableRel B.Adj] [DecidableRel R.Adj]
include hS

theorem degree_at : (B ⊔ R).degree v = B.degree v + R.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1
    ext y
    simp
  · rw [Finset.disjoint_left]
    intro y hB hR
    rw [mem_neighborFinset] at hB hR
    by_cases hy : y = v
    · exact B.loopless.irrefl _ (hy ▸ hB)
    · exact hS hy hB.symm hR.symm

/-- The odd vertices of `B ⊔ R`: those of each side away from `v`, and `v` itself. -/
theorem oddCount_sup :
    oddCount (B ⊔ R) = #{x ∈ univ \ {v} | Odd (B.degree x)} +
      #{x ∈ univ \ {v} | Odd (R.degree x)} + (B.degree v + R.degree v) % 2 := by
  unfold oddCount
  rw [card_odd_eq_sum, card_odd_eq_sum, card_odd_eq_sum, ← add_sum_erase _ _ (mem_univ v),
    hS.degree_at]
  have he : univ.erase v = univ \ {v} := by ext; simp
  rw [he, ← sum_add_distrib]
  have : ∑ x ∈ univ \ {v}, (B ⊔ R).degree x % 2 =
      ∑ x ∈ univ \ {v}, (B.degree x % 2 + R.degree x % 2) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hxv : x ≠ v := by simpa using hx
    rcases hS.degree_side hxv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
  omega

/-- **Exactness at a cut vertex.** The block lower bound is attained iff each side's demand at
`v` fits into the other side's degree there, plus one when `v` has odd degree. -/
theorem pathNumber_eq_iff :
    pathNumber (B ⊔ R) = oddCount (B ⊔ R) / 2 + rootedCost B {v} + rootedCost R {v} ↔
      demand B v ≤ R.degree v + (B.degree v + R.degree v) % 2 ∧
        demand R v ≤ B.degree v + (B.degree v + R.degree v) % 2 := by
  obtain ⟨⟨TB, TR, hTB, hTR, hk⟩, hmin⟩ := Glue.pathNumber_glue v hS
  have hodd := hS.oddCount_sup
  have hlow := hS.pathNumber_ge
  constructor
  · intro heq
    have e1 := TB.freeCount_eq_root v
    have e2 := TR.freeCount_eq_root v
    obtain ⟨a, ha⟩ := TB.excess_even {v}
    obtain ⟨b, hb⟩ := TR.excess_even {v}
    obtain ⟨c, hc⟩ := TB.freeCount_even
    obtain ⟨d, hd⟩ := TR.freeCount_even
    obtain ⟨kB, hkB⟩ := TB.card_freeAt_add_even v
    obtain ⟨kR, hkR⟩ := TR.card_freeAt_add_even v
    have cB := rootedCost_le (U := {v}) hTB
    have cR := rootedCost_le (U := {v}) hTR
    have hoptB : TB.excess {v} / 2 = rootedCost B {v} := by omega
    have hoptR : TR.excess {v} / 2 = rootedCost R {v} := by omega
    have dB := demand_le hTB hoptB
    have dR := demand_le hTR hoptR
    omega
  · rintro ⟨hDB, hDR⟩
    refine le_antisymm ?_ hlow
    obtain ⟨SB, hSB, hcB, htB⟩ := demand_spec B v
    obtain ⟨SR, hSR, hcR, htR⟩ := demand_spec R v
    obtain ⟨kB, hkB⟩ := SB.card_freeAt_add_even v
    obtain ⟨kR, hkR⟩ := SR.card_freeAt_add_even v
    set ε := (B.degree v + R.degree v) % 2
    -- targets: `max(D_B, D_R − ε)` and `max(D_R, D_B − ε)`
    obtain ⟨TB', hTB', htB', hxB⟩ := SB.exists_raise v hSB
      ((max (demand B v) (demand R v - ε) - demand B v) / 2) (by omega)
    obtain ⟨TR', hTR', htR', hxR⟩ := SR.exists_raise v hSR
      ((max (demand R v) (demand B v - ε) - demand R v) / 2) (by omega)
    have exB := SB.excess_congr v hxB
    have exR := SR.excess_congr v hxR
    have e1 := TB'.freeCount_eq_root v
    have e2 := TR'.freeCount_eq_root v
    obtain ⟨a, ha⟩ := SB.excess_even {v}
    obtain ⟨b, hb⟩ := SR.excess_even {v}
    have := hmin ⟨TB', TR', hTB', hTR', rfl⟩
    omega

end Sep

/-! ### Leaves again: how many are needed -/

section Star

variable {S : SimpleGraph V} [DecidableRel S.Adj] {v : V} (hst : IsStar S v)
include hst

theorem IsStar.excess_eq_zero (T : Transitions S) : T.excess {v} = 0 := by
  unfold Transitions.excess
  refine sum_eq_zero fun x hx ↦ ?_
  have hxv : x ≠ v := by simpa using hx
  rw [hst.card_freeAt T hxv]
  have := hst.degree_le_one hxv
  omega

theorem IsStar.rootedCost_eq_zero : rootedCost S {v} = 0 := by
  have := rootedCost_le (U := {v}) (hst.twoBreaks (Transitions.pairUp (G := S) v 0))
  rw [hst.excess_eq_zero] at this
  omega

theorem IsStar.demand_le : demand S v ≤ S.degree v % 2 := by
  have hk : 2 * (S.degree v / 2) ≤ S.degree v := by omega
  have h := Gallai.demand_le (hst.twoBreaks (Transitions.pairUp (G := S) v (S.degree v / 2)))
    (by rw [hst.excess_eq_zero, hst.rootedCost_eq_zero])
  rw [Transitions.card_freeAt_pairUp v _ hk] at h
  omega

end Star

/-- **Leaves at `v`, exactly when the formula holds.** With `L` leaves at `v`,
`p(B ⊔ S) = odd/2 + c_v(B)` iff `D_v(B) ≤ L + ε`. In particular `L ≥ deg_B v` suffices
(`pathNumber_leaves`), and a single leaf suffices when `D_v(B) ≤ 1`. -/
theorem pathNumber_leaves_iff {B S : SimpleGraph V} [DecidableRel B.Adj] [DecidableRel S.Adj]
    {v : V} (hS : Sep B S v) (hst : IsStar S v) :
    pathNumber (B ⊔ S) = oddCount (B ⊔ S) / 2 + rootedCost B {v} ↔
      demand B v ≤ S.degree v + (B.degree v + S.degree v) % 2 := by
  have h := hS.pathNumber_eq_iff
  rw [hst.rootedCost_eq_zero, add_zero] at h
  rw [h]
  have := hst.demand_le
  constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, by omega⟩

end Gallai
