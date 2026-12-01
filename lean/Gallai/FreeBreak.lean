import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic

/-!
# The free-break lemma

Paper (vault `Proofs/Cactus theorem.md`, "Lemma (free breaks)"): at a vertex of degree
`d ≥ 3`, the edges can be paired so that no pair lies inside one class (one cycle), leaving
`d mod 2` edges unpaired.

Abstract form (`exists_pairing`): a finite set `s` whose elements have classes, each class
with at most 2 members of `s`, and `#s ≥ 3`. Then there is a pairing (symmetric, at most one
partner each) of elements of different classes, with at most `#s % 2` elements unpaired.

Proof: induction, removing two elements of different classes each time. The only delicate
size is 4, where the first element must come from a class of size 2, so that the last two
are not left in one class.
-/

namespace Gallai

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A pairing on `s` across classes, with `free` elements unpaired. -/
def IsPairing (s : Finset α) (cls : α → β) (M : α → α → Prop) : Prop :=
  (∀ a b, M a b → M b a) ∧ (∀ a b, M a b → a ∈ s ∧ cls a ≠ cls b) ∧
    (∀ a b c, M a b → M a c → b = c)

/-- The unpaired elements. -/
noncomputable def unpaired (s : Finset α) (M : α → α → Prop) : Finset α := by
  classical exact s.filter fun a ↦ ∀ b, ¬ M a b

theorem mem_unpaired {s : Finset α} {M : α → α → Prop} {a : α} :
    a ∈ unpaired s M ↔ a ∈ s ∧ ∀ b, ¬ M a b := by
  classical
  unfold unpaired
  rw [mem_filter]

/-- The induction: allowed are all sizes except "two elements of one class". -/
theorem exists_pairing_aux (cls : α → β) (n : ℕ) : ∀ s : Finset α, #s = n →
    (∀ a ∈ s, #(s.filter (cls · = cls a)) ≤ 2) →
    ¬ (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ cls a = cls b ∧ #s = 2) →
    ∃ M, IsPairing s cls M ∧ #(unpaired s M) ≤ #s % 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hcls hbad
  classical
  -- sizes 0 and 1: pair nothing
  by_cases hsmall : #s ≤ 1
  · refine ⟨fun _ _ ↦ False, ⟨by simp, by simp, by simp⟩, ?_⟩
    have : unpaired s (fun _ _ ↦ False) = s := by
      ext a; simp [mem_unpaired]
    rw [this]
    omega
  push Not at hsmall
  -- choose `a`: from a class of size 2 if there is one
  obtain ⟨a, ha, ha2⟩ : ∃ a ∈ s, (∃ a' ∈ s, a' ≠ a ∧ cls a' = cls a) ∨
      ∀ a₀ ∈ s, ∀ a₁ ∈ s, a₀ ≠ a₁ → cls a₀ ≠ cls a₁ := by
    by_cases hex : ∃ a ∈ s, ∃ a' ∈ s, a' ≠ a ∧ cls a' = cls a
    · obtain ⟨a, ha, h⟩ := hex; exact ⟨a, ha, Or.inl h⟩
    · push Not at hex
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #s)
      exact ⟨a, ha, Or.inr fun a₀ h₀ a₁ h₁ hne heq ↦ hex a₁ h₁ a₀ h₀ hne heq⟩
  -- choose `b` of a different class
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ s, cls b ≠ cls a := by
    by_contra hc
    push Not at hc
    have : s ⊆ s.filter (cls · = cls a) := fun x hx ↦ mem_filter.mpr ⟨hx, hc x hx⟩
    have h1 := card_le_card this
    have h2 := hcls a ha
    -- all of `s` in one class: size 2, excluded
    have hs2 : #s = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs2
    exact hbad ⟨x, by simp, y, by simp, hxy, by rw [hc x (by simp), hc y (by simp)], hs2⟩
  have hne : a ≠ b := fun h ↦ hab (h ▸ rfl)
  set s' := (s.erase a).erase b with hs'
  have hcard' : #s' = #s - 2 := by
    rw [hs', card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hb⟩), card_erase_of_mem ha]; omega
  have hsub : s' ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have ha' : a ∉ s' := by simp [hs']
  have hb' : b ∉ s' := by simp [hs']
  -- the rest still qualifies
  have hcls' : ∀ x ∈ s', #(s'.filter (cls · = cls x)) ≤ 2 := fun x hx ↦
    (card_le_card (filter_subset_filter _ hsub)).trans (hcls x (hsub hx))
  have hbad' : ¬ (∃ c ∈ s', ∃ d ∈ s', c ≠ d ∧ cls c = cls d ∧ #s' = 2) := by
    rintro ⟨c, hc, d, hd, hcd, hcls_cd, hs'2⟩
    rcases ha2 with ⟨a', ha's, ha'a, hcls_a'⟩ | hdistinct
    · -- `a` has a class mate `a'`; it is in `s'`, so `s' = {c, d}` holds `a'`
      have ha's' : a' ∈ s' := by
        simp only [hs', mem_erase]
        exact ⟨fun h ↦ hab (h ▸ hcls_a'), ha'a, ha's⟩
      have hcd' : s' = {c, d} := by
        symm; apply eq_of_subset_of_card_le
        · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · rw [hs'2, card_pair hcd]
      rw [hcd'] at ha's'
      simp only [mem_insert, mem_singleton] at ha's'
      -- then `a`, `c`, `d` are three members of one class
      have hc_a : cls c = cls a ∧ cls d = cls a := by
        rcases ha's' with rfl | rfl
        · exact ⟨hcls_a', hcls_cd ▸ hcls_a'⟩
        · exact ⟨hcls_cd.trans hcls_a', hcls_a'⟩
      have h3 : ({a, c, d} : Finset α) ⊆ s.filter (cls · = cls a) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨ha, rfl⟩
        · exact ⟨hsub hc, hc_a.1⟩
        · exact ⟨hsub hd, hc_a.2⟩
      have := (card_le_card h3).trans (hcls a ha)
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ ha' (h ▸ hc), fun h ↦ ha' (h ▸ hd)⟩), card_pair hcd] at this
      omega
    · exact hdistinct c (hsub hc) d (hsub hd) hcd hcls_cd
  obtain ⟨M', ⟨hsymm', hmem', huniq'⟩, hfree'⟩ := ih _ (by omega) s' rfl hcls' hbad'
  -- add the pair `a b`
  let M : α → α → Prop := fun x y ↦ M' x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have hM's : ∀ x y, M' x y → x ∈ s' ∧ y ∈ s' := fun x y h ↦
    ⟨(hmem' x y h).1, (hmem' y x (hsymm' x y h)).1⟩
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (hsymm' x y h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rintro x y (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hsub (hmem' x y h).1, (hmem' x y h).2⟩
    · exact ⟨ha, Ne.symm hab⟩
    · exact ⟨hb, hab⟩
  · rintro x y z (h₁ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h₂ | ⟨h₃, rfl⟩ | ⟨h₃, rfl⟩)
    · exact huniq' x y z h₁ h₂
    · exact absurd (hM's _ _ h₁).1 (h₃ ▸ ha')
    · exact absurd (hM's _ _ h₁).1 (h₃ ▸ hb')
    · exact absurd (hM's _ _ h₂).1 ha'
    · rfl
    · exact absurd h₃ hne
    · exact absurd (hM's _ _ h₂).1 hb'
    · exact absurd h₃.symm hne
    · rfl
  · have : unpaired s M = unpaired s' M' := by
      ext x
      rw [mem_unpaired, mem_unpaired]
      constructor
      · rintro ⟨hx, hfree⟩
        refine ⟨?_, fun y hy ↦ hfree y (Or.inl hy)⟩
        simp only [hs', mem_erase]
        exact ⟨fun h ↦ hfree a (Or.inr (Or.inr ⟨h, rfl⟩)),
          fun h ↦ hfree b (Or.inr (Or.inl ⟨h, rfl⟩)), hx⟩
      · rintro ⟨hx, hfree⟩
        refine ⟨hsub hx, ?_⟩
        rintro y (h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact hfree y h
        · exact ha' hx
        · exact hb' hx
    rw [this]
    have : #s' % 2 = #s % 2 := by omega
    omega

/-- **Free-break lemma.** -/
theorem exists_pairing (s : Finset α) (cls : α → β)
    (hcls : ∀ a ∈ s, #(s.filter (cls · = cls a)) ≤ 2) (h3 : 3 ≤ #s) :
    ∃ M, IsPairing s cls M ∧ #(unpaired s M) ≤ #s % 2 :=
  exists_pairing_aux cls _ s rfl hcls fun ⟨_, _, _, _, _, _, h⟩ ↦ by omega

end Gallai
