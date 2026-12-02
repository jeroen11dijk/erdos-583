import Gallai.Reroute

/-!
# Lovász's rerouting step: the whole decomposition

Paper: vault `Proofs/Lovász paths and cycles.md`, Steps 3–4.

`G'` is `G₁` without the edges `a x` for `a ∈ R`, and every neighbour of `x` is odd in `G'`.
Then a decomposition of `G'` gives one of `G₁` with the same number of pieces
(`LDecomp.reroute`).

Differences from the paper, to make it formal:
* every neighbour `a` of `x` gets a fixed path `pc a` ending at `a` (`ori a`: read from `a`);
* `pred a` is the vertex just before `x` on `ori a`, if `x` is on it;
* instead of Lovász's chains `a_{i,μ}`, `H'` is the closure of `R` under `pred`. We only need
  that `pred` is injective (`K2`), never that the chains stop;
* the counting (`#R` new edges in total) replaces checking each edge by hand. A list of the
  right length that covers every edge has no repeats.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pieceEdges_ne_nil {G : SimpleGraph V} :
    ∀ {p : List V × Bool}, IsPiece G p → pieceEdges p ≠ []
  | (l, false), h => fun he ↦ by
    have h1 := length_edgesOf l
    have h2 := h.2.2
    rw [show edgesOf l = [] from he] at h1
    simp at h1
    omega
  | (l, true), h => fun he ↦ by
    have h1 := length_edgesOf (l ++ l.take 1)
    rw [show edgesOf (l ++ l.take 1) = [] from he] at h1
    have h2 := h.2.2
    simp at h1
    omega

theorem head_ne_last {p : List V} (hnd : p.Nodup) (hlen : 2 ≤ p.length) {a : V}
    (hh : p.head? = some a) (hl : p.getLast? = some a) : False := by
  match p, hnd, hlen with
  | b :: c :: t, hnd, _ =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_cons_cons] at hl
    exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hl)

namespace LDecomp

variable {G : SimpleGraph V} [DecidableRel G.Adj] (L : LDecomp G)

/-- Every piece has an edge, so no piece is listed twice. -/
theorem pieces_nodup : L.pieces.Nodup := by
  have h := (List.nodup_flatMap.mp L.nodup).2
  refine h.imp_of_mem fun {a b} ha _ hab hEq ↦ ?_
  subst hEq
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (pieceEdges_ne_nil (L.valid a ha))
  exact hab he he

/-- An edge lies on only one piece. -/
theorem eq_of_mem_pieceEdges {p q : List V × Bool} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces)
    {e : Sym2 V} (hep : e ∈ pieceEdges p) (heq : e ∈ pieceEdges q) : p = q := by
  by_contra hne
  have hpw := (List.nodup_flatMap.mp L.nodup).2
  have : Std.Symm (Function.onFun List.Disjoint (pieceEdges (V := V))) :=
    ⟨fun _ _ h ↦ h.symm⟩
  exact hpw.forall hp hq hne hep heq

/-- The pieces have `|E|` edges in total. -/
theorem length_flatMap : (L.pieces.flatMap pieceEdges).length = #G.edgeFinset := by
  rw [← List.toFinset_card_of_nodup L.nodup]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_flatMap, mem_edgeFinset]
  exact ⟨fun ⟨p, hp, he⟩ ↦ pieceEdges_subset (L.valid p hp) e he, fun he ↦ L.covers e he⟩

end LDecomp

/-- A list of edges of `G` that covers every edge and has length `|E|` has no repeats. -/
theorem nodup_of_cover {G : SimpleGraph V} [DecidableRel G.Adj] {l : List (Sym2 V)}
    (hsub : ∀ e ∈ l, e ∈ G.edgeSet) (hcov : ∀ e ∈ G.edgeSet, e ∈ l)
    (hlen : l.length = #G.edgeFinset) : l.Nodup := by
  have hfin : l.toFinset = G.edgeFinset := by
    ext e
    simp only [List.mem_toFinset, mem_edgeFinset]
    exact ⟨hsub e, hcov e⟩
  have h : #(l : Multiset (Sym2 V)).toFinset = Multiset.card (l : Multiset (Sym2 V)) := by
    rw [Multiset.coe_card]
    show #l.toFinset = l.length
    rw [hfin, hlen]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp h)

/-- `#{h, l}.filter P` for two different elements. -/
theorem card_filter_pair {h l : V} (hne : h ≠ l) (P : V → Prop) [DecidablePred P] :
    #(({h, l} : Finset V).filter P) = (if P h then 1 else 0) + (if P l then 1 else 0) := by
  rw [filter_insert, filter_singleton]
  by_cases hh : P h <;> by_cases hl : P l <;> simp [hh, hl, hne]

/-- **Lovász's rerouting step.** -/
theorem LDecomp.reroute {G' G₁ : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G₁.Adj]
    (hle : G' ≤ G₁) (x : V) (R : Finset V)
    (hRx : ∀ a ∈ R, G₁.Adj a x) (hRx' : ∀ a ∈ R, ¬ G'.Adj a x)
    (hE : ∀ e ∈ G₁.edgeSet, e ∈ G'.edgeSet ∨ ∃ a ∈ R, e = s(a, x))
    (hodd : ∀ a, G₁.Adj a x → Odd (G'.degree a))
    (L : LDecomp G') : ∃ L₁ : LDecomp G₁, L₁.pieces.length = L.pieces.length := by
  classical
  /- 1. A path `pc a` ending at each neighbour `a` of `x`, read from `a` as `ori a`. -/
  have hend : ∀ a, ∃ l : List V, G₁.Adj a x →
      (l, false) ∈ L.pieces ∧ (l.head? = some a ∨ l.getLast? = some a) := fun a ↦ by
    by_cases h : G₁.Adj a x
    · obtain ⟨l, hl⟩ := L.exists_end_of_odd (hodd a h)
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨[], fun h' ↦ absurd h' h⟩
  choose pc hpc using hend
  have pc_valid : ∀ a, G₁.Adj a x → IsPiece G' (pc a, false) :=
    fun a ha ↦ L.valid _ (hpc a ha).1
  obtain ⟨ori, hori⟩ : ∃ ori : V → List V,
      ∀ a, ori a = if (pc a).head? = some a then pc a else (pc a).reverse := ⟨_, fun _ ↦ rfl⟩
  have ori_head : ∀ a, G₁.Adj a x → (ori a).head? = some a := fun a ha ↦ by
    rw [hori]
    split_ifs with h
    · exact h
    · rw [List.head?_reverse]
      exact (hpc a ha).2.resolve_left h
  have mem_ori : ∀ a v, v ∈ ori a ↔ v ∈ pc a := fun a v ↦ by
    rw [hori]; split_ifs <;> simp
  have edges_ori : ∀ a e, e ∈ edgesOf (ori a) ↔ e ∈ edgesOf (pc a) := fun a e ↦ by
    rw [hori]; split_ifs
    · rfl
    · exact mem_edgesOf_reverse
  /- 2. `pred a`: the vertex just before `x` on `ori a`. -/
  obtain ⟨pred, hpred⟩ : ∃ pred : V → Option V, ∀ a, pred a =
      if G₁.Adj a x ∧ x ∈ pc a then (before x (ori a)).getLast? else none := ⟨_, fun _ ↦ rfl⟩
  have K1 : ∀ a c, pred a = some c →
      G₁.Adj a x ∧ x ∈ pc a ∧ s(c, x) ∈ edgesOf (pc a) ∧ G'.Adj c x := by
    intro a c h
    rw [hpred] at h
    split_ifs at h with hc
    obtain ⟨ha, hx⟩ := hc
    have hxo : x ∈ ori a := (mem_ori a x).mpr hx
    obtain ⟨hsplit, -⟩ := split_of_mem hxo
    have hce : s(c, x) ∈ edgesOf (ori a) := by
      rw [hsplit, mem_edgesOf_split]
      exact Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩))
    rw [edges_ori] at hce
    exact ⟨ha, hx, hce, edgesOf_subset G' (pc_valid a ha).2.1 _ hce⟩
  have pred_some : ∀ a, G₁.Adj a x → x ∈ pc a → ∃ c, pred a = some c := by
    intro a ha hx
    rw [hpred, if_pos ⟨ha, hx⟩]
    have hxo : x ∈ ori a := (mem_ori a x).mpr hx
    obtain ⟨hsplit, -⟩ := split_of_mem hxo
    cases hA : before x (ori a) with
    | nil =>
      have := ori_head a ha
      rw [hsplit, hA] at this
      simp at this
      exact absurd this.symm ha.ne
    | cons b t => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil b t)⟩
  /- On one path through `x`, `pred` reads `before` from the head and `after` from the end. -/
  have predval : ∀ d, G₁.Adj d x → x ∈ pc d → pred d =
      if (pc d).head? = some d then (before x (pc d)).getLast? else (after x (pc d)).head? := by
    intro d hd hx
    rw [hpred, if_pos ⟨hd, hx⟩, hori]
    split_ifs with hh
    · rfl
    · rw [(before_reverse (pc_valid d hd).1 hx).1, List.getLast?_reverse]
  have K2 : ∀ a b c, pred a = some c → pred b = some c → a = b := by
    intro a b c hac hbc
    obtain ⟨ha, hxa, hea, -⟩ := K1 a c hac
    obtain ⟨hb, hxb, heb, -⟩ := K1 b c hbc
    have hp : pc a = pc b :=
      (Prod.mk.inj (L.eq_of_mem_pieceEdges (hpc a ha).1 (hpc b hb).1 hea heb)).1
    by_contra hab
    have hva := predval a ha hxa
    have hvb := predval b hb hxb
    rw [hac] at hva
    rw [hbc, ← hp] at hvb
    obtain ⟨hnd, -, hlen⟩ := pc_valid a ha
    obtain ⟨hsplit, -⟩ := split_of_mem hxa
    have hdisj : c ∈ before x (pc a) → c ∈ after x (pc a) → False := by
      intro h1 h2
      have hnd' := hnd
      rw [hsplit] at hnd'
      exact (List.nodup_append.mp hnd').2.2 c h1 c (List.mem_cons_of_mem _ h2) rfl
    by_cases hha : (pc a).head? = some a <;> by_cases hhb : (pc a).head? = some b
    · exact hab (Option.some.inj (hha.symm.trans hhb))
    · rw [if_pos hha] at hva
      rw [if_neg hhb] at hvb
      exact hdisj (List.mem_of_getLast? hva.symm) (List.mem_of_mem_head? hvb.symm)
    · rw [if_neg hha] at hva
      rw [if_pos hhb] at hvb
      exact hdisj (List.mem_of_getLast? hvb.symm) (List.mem_of_mem_head? hva.symm)
    · have hla := (hpc a ha).2.resolve_left hha
      have hlb := (hpc b hb).2.resolve_left (hp ▸ hhb)
      rw [← hp] at hlb
      exact hab (Option.some.inj (hla.symm.trans hlb))
  /- 3. `H'`: the closure of `R` under `pred`. -/
  obtain ⟨it, hit0, hitS⟩ : ∃ it : ℕ → V → Option V,
      (∀ r, it 0 r = some r) ∧ ∀ n r, it (n + 1) r = (it n r).bind pred :=
    ⟨fun n r ↦ (fun o ↦ o.bind pred)^[n] (some r), fun _ ↦ rfl,
      fun n r ↦ Function.iterate_succ_apply' _ _ _⟩
  obtain ⟨H', hH'⟩ : ∃ H' : Finset V, ∀ b, b ∈ H' ↔ ∃ r ∈ R, ∃ n, it n r = some b :=
    ⟨univ.filter fun b ↦ ∃ r ∈ R, ∃ n, it n r = some b, fun b ↦ by simp⟩
  have P1 : ∀ r ∈ R, r ∈ H' := fun r hr ↦ (hH' r).mpr ⟨r, hr, 0, hit0 r⟩
  have P2 : ∀ b c, b ∈ H' → pred b = some c → c ∈ H' := by
    intro b c hb hbc
    obtain ⟨r, hr, n, hn⟩ := (hH' b).mp hb
    exact (hH' c).mpr ⟨r, hr, n + 1, by rw [hitS, hn, Option.bind_some, hbc]⟩
  have P3 : ∀ b ∈ H', b ∉ R → ∃ a ∈ H', pred a = some b := by
    intro b hb hbR
    obtain ⟨r, hr, n, hn⟩ := (hH' b).mp hb
    cases n with
    | zero => rw [hit0] at hn; cases hn; exact absurd hr hbR
    | succ m =>
      rw [hitS, Option.bind_eq_some_iff] at hn
      obtain ⟨a, ha, hab⟩ := hn
      exact ⟨a, (hH' a).mpr ⟨r, hr, m, ha⟩, hab⟩
  have P4 : ∀ b ∈ H', G₁.Adj b x := by
    intro b hb
    obtain ⟨r, hr, n, hn⟩ := (hH' b).mp hb
    induction n generalizing b with
    | zero => rw [hit0] at hn; cases hn; exact hRx r hr
    | succ m ih =>
      rw [hitS, Option.bind_eq_some_iff] at hn
      obtain ⟨a, -, hab⟩ := hn
      exact hle (K1 a b hab).2.2.2.symm.symm
  have P5 : ∀ b c, pred b = some c → c ∉ R := fun b c h hc ↦ hRx' c hc (K1 b c h).2.2.2
  /- 4. The new pieces. -/
  obtain ⟨uh, huh⟩ : ∃ uh : List V → Bool,
      ∀ p, uh p = decide (∃ a ∈ H', p.head? = some a ∧ pc a = p) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ul, hul⟩ : ∃ ul : List V → Bool,
      ∀ p, ul p = decide (∃ a ∈ H', p.getLast? = some a ∧ pc a = p) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : List V × Bool → List V × Bool,
      ∀ q, f q = if q.2 = true then q else newOpen x q.1 (uh q.1) (ul q.1) := ⟨_, fun _ ↦ rfl⟩
  have f_open : ∀ p, f (p, false) = newOpen x p (uh p) (ul p) := fun p ↦ by
    rw [hf]; rfl
  have f_closed : ∀ p, f (p, true) = (p, true) := fun p ↦ by rw [hf]; rfl
  have valid₁ : ∀ q ∈ L.pieces, IsPiece G₁ (f q) := by
    rintro ⟨p, b⟩ hq
    cases b
    · rw [f_open]
      refine isPiece_newOpen hle (L.valid _ hq) (fun h a ha ↦ ?_) (fun h a ha ↦ ?_)
      · rw [huh, decide_eq_true_iff] at h
        obtain ⟨a', ha'H, hhd, -⟩ := h
        rw [Option.mem_def, hhd, Option.some.injEq] at ha
        exact ha ▸ P4 a' ha'H
      · rw [hul, decide_eq_true_iff] at h
        obtain ⟨a', ha'H, hlt, -⟩ := h
        rw [Option.mem_def, hlt, Option.some.injEq] at ha
        exact ha ▸ P4 a' ha'H
    · rw [f_closed]
      exact (L.valid _ hq).mono hle
  /- 5. Every edge of `G₁` is covered. -/
  have cover₁ : ∀ e ∈ G₁.edgeSet, ∃ q ∈ L.pieces, e ∈ pieceEdges (f q) := by
    intro e he
    by_cases hex : ∃ a ∈ H', e = s(a, x)
    · obtain ⟨a, haH, rfl⟩ := hex
      have ha := P4 a haH
      refine ⟨(pc a, false), (hpc a ha).1, ?_⟩
      rw [f_open]
      rcases (hpc a ha).2 with hh | hl
      · have : uh (pc a) = true := by
          rw [huh, decide_eq_true_iff]; exact ⟨a, haH, hh, rfl⟩
        rw [this]
        exact head_mem_newOpen hh ha.ne
      · have : ul (pc a) = true := by
          rw [hul, decide_eq_true_iff]; exact ⟨a, haH, hl, rfl⟩
        rw [this]
        exact last_mem_newOpen hl ha.ne
    · have he' : e ∈ G'.edgeSet := by
        rcases hE e he with h | ⟨r, hr, rfl⟩
        · exact h
        · exact absurd ⟨r, P1 r hr, rfl⟩ hex
      obtain ⟨⟨p, b⟩, hq, heq⟩ := L.covers e he'
      refine ⟨(p, b), hq, ?_⟩
      cases b
      · rw [f_open]
        rcases mem_newOpen_of_mem (uh := uh p) (ul := ul p) (x := x) heq with h | ⟨hx, h⟩
        · exact h
        · exfalso
          rcases h with ⟨hu, y, hy, rfl⟩ | ⟨hu, y, hy, rfl⟩
          · rw [huh, decide_eq_true_iff] at hu
            obtain ⟨a, haH, hhd, hpa⟩ := hu
            have ha := P4 a haH
            have hv := predval a ha (hpa ▸ hx)
            rw [hpa, if_pos hhd] at hv
            exact hex ⟨y, P2 a y haH (hv.trans hy), rfl⟩
          · rw [hul, decide_eq_true_iff] at hu
            obtain ⟨a, haH, hlt, hpa⟩ := hu
            have ha := P4 a haH
            have hv := predval a ha (hpa ▸ hx)
            have hnh : ¬ p.head? = some a := fun hhd ↦ by
              obtain ⟨hnd, -, hlen⟩ := L.valid _ hq
              exact head_ne_last hnd hlen hhd hlt
            rw [hpa, if_neg hnh] at hv
            exact hex ⟨y, P2 a y haH (hv.trans hy), Sym2.eq_swap⟩
      · rw [f_closed]; exact heq
  /- 6. Counting: `#R` new edges. -/
  have hRH : R ⊆ H' := fun r hr ↦ P1 r hr
  -- the neighbours in `H'` whose path avoids `x`
  have hS : #(H'.filter fun a ↦ x ∉ pc a) = #R := by
    have hsplit := card_filter_add_card_filter_not (s := H') (p := fun a ↦ x ∉ pc a)
    have hN : #(H'.filter fun a ↦ ¬ x ∉ pc a) = #(H' \ R) := by
      obtain ⟨g, hg⟩ : ∃ g : V → V, ∀ a, g a = (pred a).getD a := ⟨_, fun _ ↦ rfl⟩
      have hgp : ∀ a ∈ H'.filter (fun a ↦ ¬ x ∉ pc a), pred a = some (g a) := by
        intro a ha
        rw [mem_filter, not_not] at ha
        obtain ⟨c, hc⟩ := pred_some a (P4 a ha.1) ha.2
        rw [hg, hc]; rfl
      rw [← card_image_of_injOn (f := g)]
      · congr 1
        ext b
        simp only [mem_image, mem_sdiff]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have := hgp a ha
          exact ⟨P2 a _ (mem_filter.mp ha).1 this, P5 a _ this⟩
        · rintro ⟨hb, hbR⟩
          obtain ⟨a, haH, hab⟩ := P3 b hb hbR
          have hxa := (K1 a b hab).2.1
          refine ⟨a, mem_filter.mpr ⟨haH, not_not.mpr hxa⟩, ?_⟩
          rw [hg, hab]; rfl
      · intro a ha b hb hab
        exact K2 a b (g a) (hgp a ha) (hab ▸ hgp b hb)
    rw [card_sdiff_of_subset hRH] at hN
    have := card_le_card hRH
    omega
  have hextra : (L.pieces.map fun q ↦ if q.2 = true then 0 else if x ∈ q.1 then 0 else
      (if uh q.1 then 1 else 0) + (if ul q.1 then 1 else 0)).sum = #R := by
    rw [← hS, ← List.sum_toFinset _ L.pieces_nodup,
      card_eq_sum_card_fiberwise (f := fun a ↦ (pc a, false)) (t := L.pieces.toFinset)]
    · refine sum_congr rfl fun q hq ↦ ?_
      rw [List.mem_toFinset] at hq
      obtain ⟨p, b⟩ := q
      cases b
      · simp only [Bool.false_eq_true, if_false]
        by_cases hx : x ∈ p
        · rw [if_pos hx]
          symm
          rw [card_eq_zero, filter_eq_empty_iff]
          intro a ha hpa
          simp only [Prod.mk.injEq, and_true] at hpa
          exact (mem_filter.mp ha).2 (hpa ▸ hx)
        · rw [if_neg hx]
          obtain ⟨hnd, -, hlen⟩ := L.valid _ hq
          obtain ⟨h, hh⟩ : ∃ h, p.head? = some h := by
            cases p with
            | nil => simp at hlen
            | cons h t => exact ⟨h, rfl⟩
          obtain ⟨l, hl⟩ : ∃ l, p.getLast? = some l :=
            ⟨_, List.getLast?_eq_some_getLast (by rintro rfl; simp at hlen)⟩
          have hhl : h ≠ l := by
            rintro rfl; exact head_ne_last hnd hlen hh hl
          have hT : ((H'.filter fun a ↦ x ∉ pc a).filter fun a ↦ (pc a, false) = (p, false)) =
              ({h, l} : Finset V).filter fun a ↦ a ∈ H' ∧ pc a = p := by
            ext a
            simp only [mem_filter, Prod.mk.injEq, and_true, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨haH, -⟩, hpa⟩
              refine ⟨?_, haH, hpa⟩
              rcases (hpc a (P4 a haH)).2 with h' | h'
              · rw [hpa, hh] at h'; exact Or.inl (Option.some.inj h').symm
              · rw [hpa, hl] at h'; exact Or.inr (Option.some.inj h').symm
            · rintro ⟨-, haH, hpa⟩
              exact ⟨⟨haH, hpa ▸ hx⟩, hpa⟩
          rw [hT, card_filter_pair hhl]
          congr 1
          · rw [huh]
            by_cases hc : h ∈ H' ∧ pc h = p
            · rw [if_pos hc, decide_eq_true ⟨h, hc.1, hh, hc.2⟩]; rfl
            · rw [if_neg hc, decide_eq_false]
              · rfl
              · rintro ⟨a, haH, hha, hpa⟩
                rw [hh, Option.some.injEq] at hha
                exact hc ⟨hha ▸ haH, hha ▸ hpa⟩
          · rw [hul]
            by_cases hc : l ∈ H' ∧ pc l = p
            · rw [if_pos hc, decide_eq_true ⟨l, hc.1, hl, hc.2⟩]; rfl
            · rw [if_neg hc, decide_eq_false]
              · rfl
              · rintro ⟨a, haH, hla, hpa⟩
                rw [hl, Option.some.injEq] at hla
                exact hc ⟨hla ▸ haH, hla ▸ hpa⟩
      · simp only [if_true]
        symm
        rw [card_eq_zero, filter_eq_empty_iff]
        intro a _ hpa
        simp at hpa
    · intro a ha
      exact List.mem_toFinset.mpr (hpc a (P4 a (mem_filter.mp ha).1)).1
  have hlen₁ : ((L.pieces.map f).flatMap pieceEdges).length = #G'.edgeFinset + #R := by
    rw [← L.length_flatMap, ← hextra, List.flatMap_map, List.length_flatMap, List.length_flatMap,
      ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    obtain ⟨p, b⟩ := q
    cases b
    · rw [f_open]
      have hne : p ≠ [] := by
        rintro rfl; have := (L.valid _ hq).2.2; simp at this
      rw [length_newOpen _ _ hne]
      rfl
    · rw [f_closed]; simp
  have hcard : #G₁.edgeFinset = #G'.edgeFinset + #R := by
    have hEq : G₁.edgeFinset = G'.edgeFinset ∪ R.image fun a ↦ s(a, x) := by
      ext e
      simp only [mem_edgeFinset, mem_union, mem_image]
      constructor
      · intro he
        rcases hE e he with h | ⟨a, ha, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (h | ⟨a, ha, rfl⟩)
        · exact edgeSet_mono hle h
        · exact hRx a ha
    rw [hEq, card_union_of_disjoint, card_image_of_injective]
    · intro a b hab
      exact Sym2.congr_left.mp hab
    · rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he'
      exact hRx' a ha (mem_edgeFinset.mp he)
  /- 7. Assemble. -/
  refine ⟨⟨L.pieces.map f, ?_, ?_, ?_⟩, by simp⟩
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact valid₁ q₀ hq₀
  · refine nodup_of_cover (G := G₁) ?_ ?_ (hlen₁.trans hcard.symm)
    · intro e he
      obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact pieceEdges_subset (valid₁ q₀ hq₀) e he
    · intro e he
      obtain ⟨q, hq, he⟩ := cover₁ e he
      exact List.mem_flatMap.mpr ⟨f q, List.mem_map_of_mem hq, he⟩
  · intro e he
    obtain ⟨q, hq, he⟩ := cover₁ e he
    exact ⟨f q, List.mem_map_of_mem hq, he⟩

end Gallai
