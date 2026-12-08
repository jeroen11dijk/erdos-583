import Gallai.Glue

/-!
# The block lower bound

Splitting a graph at a cut vertex never lowers its excess over the parity bound: the free ends
counted away from a root set `U` dominate the excess of the two sides, with the cut vertex added
to the roots. Iterated over the blocks this gives `p(G) ≥ odd(G)/2 + Σ_B c(B)`, the lower bound
of `583/explore/BLOCKS.md`.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set closed under a fixed-point-free pairing has even size. -/
theorem even_card_of_pairing {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (symm : ∀ {a b}, r a b → r b a) (ne : ∀ {a b}, r a b → a ≠ b)
    (uniq : ∀ {a b c}, r a b → r a c → b = c) :
    ∀ S : Finset α, (∀ a ∈ S, ∃ b ∈ S, r a b) → Even #S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    obtain ⟨b, hb, hab⟩ := hS a ha
    have hba : b ≠ a := (ne hab).symm
    set S' := (S.erase a).erase b
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hba, hb⟩
    have hcard : #S = #S' + 2 := by
      have h1 : #(S.erase a) = #S - 1 := card_erase_of_mem ha
      have h2 : #S' = #(S.erase a) - 1 := card_erase_of_mem hb'
      have : 0 < #S := card_pos.mpr ⟨a, ha⟩
      have : 0 < #(S.erase a) := card_pos.mpr ⟨b, hb'⟩
      omega
    have hsub : S' ⊂ S := (erase_ssubset hb').trans (erase_ssubset ha)
    have hcl : ∀ c ∈ S', ∃ d ∈ S', r c d := by
      intro c hc
      obtain ⟨hcb, hc'⟩ := mem_erase.mp hc
      obtain ⟨hca, hcS⟩ := mem_erase.mp hc'
      obtain ⟨d, hd, hcd⟩ := hS c hcS
      refine ⟨d, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hd⟩⟩, hcd⟩
      · rintro rfl
        exact hca (uniq (symm hcd) (symm hab))
      · rintro rfl
        exact hcb (uniq (symm hcd) hab)
    rw [hcard]
    exact (ih S' hsub hcl).add even_two

namespace Transitions

variable {G : SimpleGraph V} [DecidableRel G.Adj] (T : Transitions G)

/-- The number of unpaired ends at `x` has the parity of the degree of `x`. -/
theorem card_freeAt_add_even (x : V) : ∃ k, G.degree x = #(T.freeAt x) + 2 * k := by
  classical
  set P := (G.incidenceFinset x).filter fun f ↦ ∃ g, T.r x f g
  have hP : Even #P := by
    refine even_card_of_pairing (T.r x) T.symm T.ne T.uniq P fun a ha ↦ ?_
    obtain ⟨ha1, g, hg⟩ := mem_filter.mp ha
    refine ⟨g, mem_filter.mpr ⟨?_, a, T.symm hg⟩, hg⟩
    exact mem_incidenceFinset.mpr (T.inc (T.symm hg))
  obtain ⟨k, hk⟩ := hP
  refine ⟨k, ?_⟩
  rw [← card_incidenceFinset_eq_degree,
    ← card_filter_add_card_filter_not (s := G.incidenceFinset x) (fun f ↦ ∃ g, T.r x f g)]
  have : (G.incidenceFinset x).filter (fun f ↦ ¬ ∃ g, T.r x f g) = T.freeAt x := by
    ext f
    simp only [mem_filter, mem_incidenceFinset, mem_freeAt, not_exists]
    rfl
  rw [this]
  change #P + _ = _
  omega

theorem card_freeAt_le_degree (x : V) : #(T.freeAt x) ≤ G.degree x := by
  obtain ⟨k, hk⟩ := T.card_freeAt_add_even x
  omega

/-- The unpaired ends away from the roots `U`, beyond the one an odd vertex must have. Each term
is even (`excess_term_even`). -/
noncomputable def excess (U : Finset V) : ℕ := ∑ x ∈ univ \ U, (#(T.freeAt x) - G.degree x % 2)

theorem excess_term_even (x : V) : Even (#(T.freeAt x) - G.degree x % 2) := by
  obtain ⟨k, hk⟩ := T.card_freeAt_add_even x
  refine ⟨#(T.freeAt x) / 2, ?_⟩
  omega

theorem excess_even (U : Finset V) : Even (T.excess U) :=
  Finset.sum_induction _ Even (fun _ _ ↦ Even.add) ⟨0, rfl⟩ fun x _ ↦ T.excess_term_even x

/-- With no roots, the free ends are the odd vertices plus the excess. -/
theorem freeCount_eq : T.freeCount = oddCount G + T.excess ∅ := by
  classical
  unfold freeCount excess oddCount
  rw [sdiff_empty, card_filter, ← sum_add_distrib]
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

/-- The **rooted cost** of `H` with roots `U`: the least excess over pairings with two breaks on
every cycle, halved. For a block rooted at its cut vertices this is `c(B)` of `BLOCKS.md`. -/
noncomputable def rootedCost (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ :=
  sInf {k | ∃ T : Transitions H, T.TwoBreaks ∧ T.excess U / 2 = k}

theorem rootedCost_le {H : SimpleGraph V} [DecidableRel H.Adj] {U : Finset V}
    {T : Transitions H} (hT : T.TwoBreaks) : rootedCost H U ≤ T.excess U / 2 :=
  Nat.sInf_le ⟨T, hT, rfl⟩

theorem rootedCost_spec (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    ∃ T : Transitions H, T.TwoBreaks ∧ T.excess U / 2 = rootedCost H U := by
  obtain ⟨⟨T, hT, -⟩, -⟩ := pathNumber_isLeast H
  exact Nat.sInf_mem (s := {k | ∃ T : Transitions H, T.TwoBreaks ∧ T.excess U / 2 = k})
    ⟨T.excess U / 2, T, hT, rfl⟩

/-- **The path number is the parity bound plus the unrooted cost.** -/
theorem pathNumber_eq_rootedCost (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G = oddCount G / 2 + rootedCost G ∅ := by
  obtain ⟨⟨T, hT, hTk⟩, hmin⟩ := pathNumber_isLeast G
  obtain ⟨T', hT', hT'k⟩ := rootedCost_spec G ∅
  have e1 := T.freeCount_eq
  have e2 := T'.freeCount_eq
  obtain ⟨a, ha⟩ := T.excess_even ∅
  obtain ⟨b, hb⟩ := T'.excess_even ∅
  have h1 : pathNumber G ≤ T'.freeCount / 2 := hmin ⟨T', hT', rfl⟩
  have h2 : rootedCost G ∅ ≤ T.excess ∅ / 2 := rootedCost_le hT
  omega

namespace Sep

variable {B R : SimpleGraph V} {v : V} (hS : Sep B R v) [DecidableRel B.Adj] [DecidableRel R.Adj]
include hS

/-- Away from `v`, a vertex has edges on one side only. -/
theorem degree_side {x : V} (hx : x ≠ v) :
    ((B ⊔ R).degree x = B.degree x ∧ R.degree x = 0) ∨
      ((B ⊔ R).degree x = R.degree x ∧ B.degree x = 0) := by
  by_cases h : ∃ y, B.Adj x y
  · obtain ⟨y, hy⟩ := h
    have hR : ∀ z, ¬ R.Adj x z := fun z ↦ hS hx hy
    left
    refine ⟨?_, ?_⟩
    · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp [hR z]
    · rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext z
      simp [hR z]
  · push Not at h
    right
    refine ⟨?_, ?_⟩
    · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp [h z]
    · rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext z
      simp [h z]

/-- Away from `v`, restricting to the sides splits the unpaired ends. -/
theorem card_freeAt_split (T : Transitions (B ⊔ R)) {x : V} (hx : x ≠ v) :
    #((T.toSub B).freeAt x) + #((T.toSub R).freeAt x) = #(T.freeAt x) := by
  rw [← hS.card_filter_add T x]
  congr 2
  · refine T.freeAt_toSub_eq (fun e he f hf heB ↦ ?_) le_sup_left
    exact (hS.mem_left_iff he.1 hf.1 he.2 hf.2 hx).mp heB
  · refine T.freeAt_toSub_eq (fun e he f hf heR ↦ ?_) le_sup_right
    rw [hS.mem_right_iff he.1] at heR
    rw [hS.mem_right_iff hf.1]
    exact fun hfB ↦ heR ((hS.mem_left_iff he.1 hf.1 he.2 hf.2 hx).mpr hfB)

/-- **Splitting at a cut vertex does not lower the excess**, once the cut vertex is a root. -/
theorem excess_split (T : Transitions (B ⊔ R)) (U : Finset V) :
    (T.toSub B).excess (insert v U) + (T.toSub R).excess (insert v U) ≤ T.excess U := by
  unfold Transitions.excess
  rw [← sum_add_distrib]
  have hsub : univ \ insert v U ⊆ univ \ U := sdiff_subset_sdiff subset_rfl (subset_insert _ _)
  refine le_trans (le_of_eq (sum_congr rfl fun x hx ↦ ?_)) (sum_le_sum_of_subset hsub)
  have hxv : x ≠ v := fun h ↦ (mem_sdiff.mp hx).2 (h ▸ mem_insert_self _ _)
  have hsplit := hS.card_freeAt_split T hxv
  have hB := (T.toSub B).card_freeAt_le_degree x
  have hR := (T.toSub R).card_freeAt_le_degree x
  rcases hS.degree_side hxv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega

/-- **Block lower bound, one cut vertex.** The cost of `B ⊔ R` is at least the costs of the two
sides, each rooted at the cut vertex as well. -/
theorem rootedCost_le_sup (U : Finset V) :
    rootedCost B (insert v U) + rootedCost R (insert v U) ≤ rootedCost (B ⊔ R) U := by
  obtain ⟨T, hT, hTk⟩ := rootedCost_spec (B ⊔ R) U
  have h := hS.excess_split T U
  have hB := rootedCost_le (U := insert v U) (hT.toSub (le_sup_left : B ≤ B ⊔ R))
  have hR := rootedCost_le (U := insert v U) (hT.toSub (le_sup_right : R ≤ B ⊔ R))
  obtain ⟨a, ha⟩ := (T.toSub B).excess_even (insert v U)
  obtain ⟨b, hb⟩ := (T.toSub R).excess_even (insert v U)
  omega

/-- **Block lower bound for the path number**, one cut vertex:
`p(B ⊔ R) ≥ odd/2 + c_v(B) + c_v(R)`. -/
theorem pathNumber_ge :
    oddCount (B ⊔ R) / 2 + rootedCost B {v} + rootedCost R {v} ≤ pathNumber (B ⊔ R) := by
  have := hS.rootedCost_le_sup ∅
  rw [pathNumber_eq_rootedCost]
  simp only [insert_empty] at this
  omega

end Sep

end Gallai
