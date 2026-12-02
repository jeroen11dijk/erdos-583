import Gallai.PyberPrep

/-!
# Pyber's lemma: cycles in a cycle-minimal Lovász decomposition

L. Pyber, "Covering the edges of a connected graph by paths", JCTB 66 (1996), Lemma 1.1.

`LDecomp.pyber_chain`: let `L` have the fewest cycles among decompositions with the same number of
pieces, and let `x :: m` be one of its cycles. Then `x` has two different neighbours on the cycle
that have even degree in `G`.

Proof (Pyber, following Lovász): start at a cycle-neighbour `r` of `x`. While the current vertex
`a` is odd, it ends some path `pc a`; if that path passes through `x`, step to the vertex just
before `x` on it (`pred`). `pred` is injective and never returns a cycle-neighbour of `x`, so the
chain stops, at a vertex `e`. If `e` is odd (its path avoids `x`), or even but off the cycle, an
exchange gives a decomposition with one cycle fewer:
* open the cycle at `rx`;
* shift each chain path by one edge at `x` (`newOpen`);
* `e` odd: extend `pc e` by `ex`;  `e` even: attach `ex` to the opened cycle.
Edge-disjointness again comes from counting.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LDecomp.pyber_chain {G : SimpleGraph V} [DecidableRel G.Adj] (L : LDecomp G)
    (hmin : ∀ L' : LDecomp G, L'.pieces.length = L.pieces.length → L.ncyc ≤ L'.ncyc)
    {x : V} {m : List V} (hC : (x :: m, true) ∈ L.pieces) :
    ∃ y z, y ≠ z ∧ y ∈ m ∧ z ∈ m ∧ G.Adj y x ∧ G.Adj z x ∧
      Even (G.degree y) ∧ Even (G.degree z) := by
  classical
  /- 0. The cycle `x :: m`. -/
  obtain ⟨hCnd, hCch, hC3⟩ := L.valid _ hC
  have hxm : x ∉ m := (List.nodup_cons.mp hCnd).1
  have hmnd : m.Nodup := (List.nodup_cons.mp hCnd).2
  have hm2 : 2 ≤ m.length := by simp at hC3; omega
  obtain ⟨a₁, m', hm'⟩ : ∃ a₁ m', m = a₁ :: m' := by
    cases m with
    | nil => simp at hm2
    | cons a t => exact ⟨a, t, rfl⟩
  have hmne : m ≠ [] := by rw [hm']; simp
  set a₂ := m.getLast hmne with ha₂
  have hCE : pieceEdges (x :: m, true) = edgesOf (x :: m ++ [x]) := rfl
  -- the two edges of the cycle at `x`
  have hE1 : pieceEdges (x :: m, true) = s(a₁, x) :: edgesOf (m ++ [x]) := by
    rw [hCE, List.cons_append, edgesOf_cons]
    have : (m ++ [x]).head? = some a₁ := by rw [hm']; rfl
    rw [this, Sym2.eq_swap]; rfl
  have hE2 : pieceEdges (x :: m, true) = edgesOf (x :: m) ++ [s(a₂, x)] := by
    rw [hCE, edgesOf_concat]
    have : (x :: m).getLast? = some a₂ := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons hmne]
    rw [this]; rfl
  have hadj1 : G.Adj a₁ x :=
    pieceEdges_subset (L.valid _ hC) _ (by rw [hE1]; exact List.mem_cons_self)
  have hadj2 : G.Adj a₂ x :=
    pieceEdges_subset (L.valid _ hC) s(a₂, x) (by rw [hE2]; simp)
  have ha₁m : a₁ ∈ m := by rw [hm']; exact List.mem_cons_self
  have ha₂m : a₂ ∈ m := List.getLast_mem hmne
  have ha12 : a₁ ≠ a₂ := by
    intro h
    have hl : m.getLast? = some a₁ := by rw [List.getLast?_eq_some_getLast hmne, ← ha₂, h]
    have hh : m.head? = some a₁ := by rw [hm']; rfl
    exact head_ne_last hmnd hm2 hh hl
  /- 1. A path `pc a` ending at each odd neighbour `a` of `x`, read from `a` as `ori a`. -/
  have hend : ∀ a, ∃ l : List V, (G.Adj a x ∧ Odd (G.degree a)) →
      (l, false) ∈ L.pieces ∧ (l.head? = some a ∨ l.getLast? = some a) := fun a ↦ by
    by_cases h : Odd (G.degree a)
    · obtain ⟨l, hl⟩ := L.exists_end_of_odd h
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨[], fun h' ↦ absurd h'.2 h⟩
  choose pc hpc using hend
  have pc_valid : ∀ a, G.Adj a x ∧ Odd (G.degree a) → IsPiece G (pc a, false) :=
    fun a ha ↦ L.valid _ (hpc a ha).1
  obtain ⟨ori, hori⟩ : ∃ ori : V → List V,
      ∀ a, ori a = if (pc a).head? = some a then pc a else (pc a).reverse := ⟨_, fun _ ↦ rfl⟩
  have ori_head : ∀ a, G.Adj a x ∧ Odd (G.degree a) → (ori a).head? = some a := fun a ha ↦ by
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
      if (G.Adj a x ∧ Odd (G.degree a)) ∧ x ∈ pc a then (before x (ori a)).getLast? else none :=
    ⟨_, fun _ ↦ rfl⟩
  have K1 : ∀ a c, pred a = some c →
      (G.Adj a x ∧ Odd (G.degree a)) ∧ x ∈ pc a ∧ s(c, x) ∈ edgesOf (pc a) ∧ G.Adj c x := by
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
    exact ⟨ha, hx, hce, edgesOf_subset G (pc_valid a ha).2.1 _ hce⟩
  have pred_some : ∀ a, G.Adj a x ∧ Odd (G.degree a) → x ∈ pc a → ∃ c, pred a = some c := by
    intro a ha hx
    rw [hpred, if_pos ⟨ha, hx⟩]
    have hxo : x ∈ ori a := (mem_ori a x).mpr hx
    obtain ⟨hsplit, -⟩ := split_of_mem hxo
    cases hA : before x (ori a) with
    | nil =>
      have := ori_head a ha
      rw [hsplit, hA] at this
      simp at this
      exact absurd this.symm ha.1.ne
    | cons b t => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil b t)⟩
  have predval : ∀ d, G.Adj d x ∧ Odd (G.degree d) → x ∈ pc d → pred d =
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
  -- a cycle edge at `x` is on no path, so `pred` never returns its other end
  have notimg : ∀ a b, s(a, x) ∈ pieceEdges (x :: m, true) → pred b ≠ some a := by
    intro a b hae hb
    obtain ⟨hb', -, hbe, -⟩ := K1 b a hb
    have := L.eq_of_mem_pieceEdges (hpc b hb').1 hC hbe hae
    simp at this
  /- 3. Chains: `it n r` is the `n`-th vertex of the chain from `r`. -/
  obtain ⟨it, hit0, hitS⟩ : ∃ it : ℕ → V → Option V,
      (∀ r, it 0 r = some r) ∧ ∀ n r, it (n + 1) r = (it n r).bind pred :=
    ⟨fun n r ↦ (fun o ↦ o.bind pred)^[n] (some r), fun _ ↦ rfl,
      fun n r ↦ Function.iterate_succ_apply' _ _ _⟩
  have J : ∀ n n' r r' y, (∀ b, pred b ≠ some r) → (∀ b, pred b ≠ some r') →
      it n r = some y → it n' r' = some y → n = n' ∧ r = r' := by
    intro n
    induction n with
    | zero =>
      intro n' r r' y hr hr' h h'
      rw [hit0] at h; cases h
      cases n' with
      | zero => rw [hit0] at h'; cases h'; exact ⟨rfl, rfl⟩
      | succ k =>
        rw [hitS, Option.bind_eq_some_iff] at h'
        obtain ⟨b, -, hb⟩ := h'
        exact absurd hb (hr b)
    | succ n ih =>
      intro n' r r' y hr hr' h h'
      rw [hitS, Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hby⟩ := h
      cases n' with
      | zero =>
        rw [hit0] at h'; cases h'
        exact absurd hby (hr' b)
      | succ k =>
        rw [hitS, Option.bind_eq_some_iff] at h'
        obtain ⟨b', hb', hby'⟩ := h'
        have := K2 b b' y hby hby'
        subst this
        obtain ⟨h1, h2⟩ := ih k r r' b hr hr' hb hb'
        exact ⟨by rw [h1], h2⟩
  have chainEnd : ∀ r, (∀ b, pred b ≠ some r) → ∃ N e, it N r = some e ∧ pred e = none ∧
      ∀ k ≤ N, ∃ b, it k r = some b := by
    intro r hr
    have hnone : ∃ n, it n r = none := by
      by_contra hall
      push Not at hall
      have hs : ∀ n, (it n r).isSome := fun n ↦ Option.isSome_iff_ne_none.mpr (hall n)
      let F : ℕ → V := fun n ↦ (it n r).get (hs n)
      have hF : Function.Injective F := by
        intro a b hab
        exact (J a b r r (F a) hr hr (by simp [F]) (by simp only [F] at hab ⊢; simp [hab])).1
      exact not_injective_infinite_finite F hF
    let n₀ := Nat.find hnone
    have hn₀ : it n₀ r = none := Nat.find_spec hnone
    have hlt : ∀ k < n₀, it k r ≠ none := fun k hk ↦ Nat.find_min hnone hk
    have hpos : n₀ ≠ 0 := by
      intro h0; rw [h0, hit0] at hn₀; cases hn₀
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hlt (n₀ - 1) (by omega))
    refine ⟨n₀ - 1, e, he, ?_, fun k hk ↦ Option.ne_none_iff_exists'.mp (hlt k (by omega))⟩
    have := hitS (n₀ - 1) r
    rw [show n₀ - 1 + 1 = n₀ by omega, hn₀, he, Option.bind_some] at this
    exact this.symm
  -- chain vertices are neighbours of `x`
  have adjIt : ∀ r, G.Adj r x → ∀ k b, it k r = some b → G.Adj b x := by
    intro r hr k
    induction k with
    | zero => intro b h; rw [hit0] at h; cases h; exact hr
    | succ k ih =>
      intro b h
      rw [hitS, Option.bind_eq_some_iff] at h
      obtain ⟨a, -, hab⟩ := h
      exact (K1 a b hab).2.2.2
  /- 4. The exchange: the chain from `r` must end at an even vertex of the cycle. -/
  have key : ∀ (r : V) (Q : List V) (Q' : V → List V), r ∈ m → G.Adj r x →
      s(r, x) ∈ pieceEdges (x :: m, true) → IsPiece G (Q, false) →
      List.Perm (pieceEdges (x :: m, true)) (s(r, x) :: edgesOf Q) →
      (∀ e, e ∉ x :: m → G.Adj e x →
        IsPiece G (Q' e, false) ∧ List.Perm (edgesOf (Q' e)) (s(e, x) :: edgesOf Q)) →
      ∀ N e, it N r = some e → pred e = none → (∀ k ≤ N, ∃ b, it k r = some b) →
        Even (G.degree e) ∧ e ∈ m := by
    intro r Q Q' hrm hrx hrC hQ hQE hQ' N e he hpe hall
    -- the chain as a set
    let H' : V → Prop := fun b ↦ ∃ k ≤ N, it k r = some b
    have hH'r : H' r := ⟨0, Nat.zero_le _, hit0 r⟩
    have hH'e : H' e := ⟨N, le_rfl, he⟩
    have Hstep : ∀ b, H' b → b ≠ e → ∃ c, pred b = some c ∧ H' c := by
      rintro b ⟨k, hk, hb⟩ hbe
      have hkN : k < N := by
        rcases Nat.lt_or_eq_of_le hk with h | rfl
        · exact h
        · rw [he] at hb; cases hb; exact absurd rfl hbe
      obtain ⟨c, hc⟩ := hall (k + 1) hkN
      refine ⟨c, ?_, k + 1, hkN, hc⟩
      rw [hitS, hb, Option.bind_some] at hc
      exact hc
    have Hnext : ∀ b c, H' b → pred b = some c → H' c := by
      intro b c hb hbc
      by_cases hbe : b = e
      · subst hbe; rw [hpe] at hbc; cases hbc
      · obtain ⟨c', hc', hH⟩ := Hstep b hb hbe
        rw [hbc] at hc'; cases hc'; exact hH
    have Hend : ∀ b, H' b → pred b = none → b = e := by
      intro b hb hn
      by_contra hbe
      obtain ⟨c, hc, -⟩ := Hstep b hb hbe
      rw [hn] at hc; cases hc
    have Hadj : ∀ b, H' b → G.Adj b x := fun b ⟨k, _, hk⟩ ↦ adjIt r hrx k b hk
    have Hodd : ∀ b, H' b → b ≠ e → Odd (G.degree b) := by
      intro b hb hbe
      obtain ⟨c, hc, -⟩ := Hstep b hb hbe
      exact (K1 b c hc).1.2
    by_contra hbad
    have hcase : Odd (G.degree e) ∨ e ∉ m := by
      by_cases ho : Odd (G.degree e)
      · exact Or.inl ho
      · exact Or.inr fun hm ↦ hbad ⟨Nat.not_odd_iff_even.mp ho, hm⟩
    -- the vertices whose path gets rerouted
    let T : V → Prop := fun b ↦ H' b ∧ Odd (G.degree b)
    have Tok : ∀ b, T b → G.Adj b x ∧ Odd (G.degree b) := fun b hb ↦ ⟨Hadj b hb.1, hb.2⟩
    have HT : ∀ b, H' b → b ≠ e → T b := fun b hb hbe ↦ ⟨hb, Hodd b hb hbe⟩
    have F0 : ∀ a, T a → x ∉ pc a → a = e := by
      intro a ha hx
      apply Hend a ha.1
      rw [hpred, if_neg]
      rintro ⟨-, h⟩; exact hx h
    have hTr : T r := by
      by_cases hre : r = e
      · subst hre
        refine ⟨hH'r, ?_⟩
        rcases hcase with h | h
        · exact h
        · exact absurd hrm h
      · exact HT r hH'r hre
    -- the opened cycle
    let Cs : List V := if Odd (G.degree e) then Q else Q' e
    have hem' : ¬ Odd (G.degree e) → e ∉ x :: m := by
      intro ho hm
      rcases List.mem_cons.mp hm with h | h
      · exact (Hadj e hH'e).ne h
      · exact hcase.resolve_left ho h
    have hCs : IsPiece G (Cs, false) := by
      simp only [Cs]
      split_ifs with ho
      · exact hQ
      · exact (hQ' e (hem' ho) (Hadj e hH'e)).1
    have hCsQ : ∀ e' ∈ edgesOf Q, e' ∈ edgesOf Cs := by
      intro e' he'
      simp only [Cs]
      split_ifs with ho
      · exact he'
      · exact (hQ' e (hem' ho) (Hadj e hH'e)).2.symm.subset (List.mem_cons_of_mem _ he')
    have hCse : ¬ Odd (G.degree e) → s(e, x) ∈ edgesOf Cs := by
      intro ho
      simp only [Cs, if_neg ho]
      exact (hQ' e (hem' ho) (Hadj e hH'e)).2.symm.subset List.mem_cons_self
    have hCslen : (edgesOf Cs).length + 1 =
        (pieceEdges (x :: m, true)).length + if Odd (G.degree e) then 0 else 1 := by
      rw [hQE.length_eq]
      simp only [Cs, List.length_cons]
      split_ifs with ho
      · rfl
      · rw [(hQ' e (hem' ho) (Hadj e hH'e)).2.length_eq]; simp
    -- flags and the new pieces
    obtain ⟨uh, huh⟩ : ∃ uh : List V → Bool,
        ∀ p, uh p = decide (∃ a, T a ∧ p.head? = some a ∧ pc a = p) := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨ul, hul⟩ : ∃ ul : List V → Bool,
        ∀ p, ul p = decide (∃ a, T a ∧ p.getLast? = some a ∧ pc a = p) := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : List V × Bool → List V × Bool, ∀ q, f q =
        if q = (x :: m, true) then (Cs, false)
        else if q.2 = true then q else newOpen x q.1 (uh q.1) (ul q.1) := ⟨_, fun _ ↦ rfl⟩
    have f_C : f (x :: m, true) = (Cs, false) := by rw [hf, if_pos rfl]
    have f_open : ∀ p, f (p, false) = newOpen x p (uh p) (ul p) := fun p ↦ by
      rw [hf, if_neg (by simp)]; rfl
    have f_closed : ∀ p, (p, true) ≠ (x :: m, true) → f (p, true) = (p, true) := fun p hp ↦ by
      rw [hf, if_neg hp]; rfl
    -- a flag on a path avoiding `x` belongs to `pc e`
    have flagE : ∀ p, x ∉ p → (uh p = true ∨ ul p = true) → T e ∧ p = pc e := by
      intro p hx h
      rcases h with h | h
      · rw [huh, decide_eq_true_iff] at h
        obtain ⟨a, ha, -, hpa⟩ := h
        have := F0 a ha (hpa ▸ hx)
        subst this
        exact ⟨ha, hpa.symm⟩
      · rw [hul, decide_eq_true_iff] at h
        obtain ⟨a, ha, -, hpa⟩ := h
        have := F0 a ha (hpa ▸ hx)
        subst this
        exact ⟨ha, hpa.symm⟩
    have noBoth : ∀ p, (p, false) ∈ L.pieces → x ∉ p → uh p = true → ul p = true → False := by
      intro p hp hx h1 h2
      rw [huh, decide_eq_true_iff] at h1
      rw [hul, decide_eq_true_iff] at h2
      obtain ⟨a, ha, hha, hpa⟩ := h1
      obtain ⟨b, hb, hlb, hpb⟩ := h2
      have hae := F0 a ha (hpa ▸ hx)
      have hbe := F0 b hb (hpb ▸ hx)
      subst hae; subst hbe
      obtain ⟨hnd, -, hlen⟩ := L.valid _ hp
      exact head_ne_last hnd hlen hha hlb
    -- every edge `bx` with `b` in the chain is covered
    have coverT : ∀ b, T b → ∃ q ∈ L.pieces, s(b, x) ∈ pieceEdges (f q) := by
      intro b hb
      have hb' := Tok b hb
      refine ⟨(pc b, false), (hpc b hb').1, ?_⟩
      rw [f_open]
      rcases (hpc b hb').2 with hh | hl
      · have : uh (pc b) = true := by
          rw [huh, decide_eq_true_iff]; exact ⟨b, hb, hh, rfl⟩
        rw [this]
        exact head_mem_newOpen hh hb'.1.ne
      · have : ul (pc b) = true := by
          rw [hul, decide_eq_true_iff]; exact ⟨b, hb, hl, rfl⟩
        rw [this]
        exact last_mem_newOpen hl hb'.1.ne
    have coverH : ∀ b, H' b → ∃ q ∈ L.pieces, s(b, x) ∈ pieceEdges (f q) := by
      intro b hb
      by_cases hbe : b = e
      · subst hbe
        by_cases ho : Odd (G.degree b)
        · exact coverT b ⟨hb, ho⟩
        · exact ⟨_, hC, by rw [f_C]; exact hCse ho⟩
      · exact coverT b (HT b hb hbe)
    have valid₁ : ∀ q ∈ L.pieces, IsPiece G (f q) := by
      rintro ⟨p, b⟩ hq
      cases b
      · rw [f_open]
        refine isPiece_newOpen le_rfl (L.valid _ hq) (fun h a ha ↦ ?_) (fun h a ha ↦ ?_)
        · rw [huh, decide_eq_true_iff] at h
          obtain ⟨a', ha'T, hhd, -⟩ := h
          rw [Option.mem_def, hhd, Option.some.injEq] at ha
          exact ha ▸ (Tok a' ha'T).1
        · rw [hul, decide_eq_true_iff] at h
          obtain ⟨a', ha'T, hlt, -⟩ := h
          rw [Option.mem_def, hlt, Option.some.injEq] at ha
          exact ha ▸ (Tok a' ha'T).1
      · by_cases hpC : (p, true) = (x :: m, true)
        · rw [hpC, f_C]; exact hCs
        · rw [f_closed p hpC]; exact L.valid _ hq
    have cover₁ : ∀ e' ∈ G.edgeSet, ∃ q ∈ L.pieces, e' ∈ pieceEdges (f q) := by
      intro e' he'
      obtain ⟨⟨p, b⟩, hq, heq⟩ := L.covers e' he'
      cases b
      · rcases mem_newOpen_of_mem (uh := uh p) (ul := ul p) (x := x) heq with h | ⟨hx, h⟩
        · exact ⟨_, hq, by rw [f_open]; exact h⟩
        · rcases h with ⟨hu, y, hy, rfl⟩ | ⟨hu, y, hy, rfl⟩
          · rw [huh, decide_eq_true_iff] at hu
            obtain ⟨a, haT, hhd, hpa⟩ := hu
            have hv := predval a (Tok a haT) (hpa ▸ hx)
            rw [hpa, if_pos hhd] at hv
            exact coverH y (Hnext a y haT.1 (hv.trans hy))
          · rw [hul, decide_eq_true_iff] at hu
            obtain ⟨a, haT, hlt, hpa⟩ := hu
            have hv := predval a (Tok a haT) (hpa ▸ hx)
            have hnh : ¬ p.head? = some a := fun hhd ↦ by
              obtain ⟨hnd, -, hlen⟩ := L.valid _ hq
              exact head_ne_last hnd hlen hhd hlt
            rw [hpa, if_neg hnh] at hv
            rw [Sym2.eq_swap]
            exact coverH y (Hnext a y haT.1 (hv.trans hy))
      · by_cases hpC : (p, true) = (x :: m, true)
        · rw [hpC] at heq
          rcases List.mem_cons.mp (hQE.subset heq) with h | h
          · rw [h]; exact coverH r hH'r
          · exact ⟨_, hC, by rw [f_C]; exact hCsQ e' h⟩
        · exact ⟨_, hq, by rw [f_closed p hpC]; exact heq⟩
    /- Counting. -/
    let flags : List V → ℕ := fun p ↦ (if uh p then 1 else 0) + (if ul p then 1 else 0)
    let w : List V × Bool → ℕ := fun q ↦
      (if q = (x :: m, true) then (if Odd (G.degree e) then 0 else 1) else 0) +
      (if q.2 = false ∧ x ∉ q.1 then flags q.1 else 0)
    let δ : List V × Bool → ℕ := fun q ↦ if q = (x :: m, true) then 1 else 0
    have w_open : ∀ p, w (p, false) = if x ∉ p then flags p else 0 := fun p ↦ by simp [w]
    have w_closed : ∀ p, w (p, true) =
        if (p, true) = (x :: m, true) then (if Odd (G.degree e) then 0 else 1) else 0 :=
      fun p ↦ by simp [w]
    have hper : ∀ q ∈ L.pieces,
        (pieceEdges (f q)).length + δ q = (pieceEdges q).length + w q := by
      rintro ⟨p, b⟩ hq
      cases b
      · have hne : p ≠ [] := by
          rintro rfl; have := (L.valid _ hq).2.2; simp at this
        rw [f_open, length_newOpen _ _ hne]
        simp only [δ, w, flags, reduceCtorEq, if_false, zero_add, add_zero, true_and]
        by_cases hx : x ∈ p
        · simp [hx]; rfl
        · simp [hx]; rfl
      · by_cases hpC : (p, true) = (x :: m, true)
        · rw [hpC, f_C]
          simp only [δ, w, if_true, Bool.true_eq_false, false_and, if_false, add_zero]
          exact hCslen
        · rw [f_closed p hpC]
          simp [δ, w, hpC]
    have hδ : (L.pieces.map δ).sum = 1 := by
      rw [sum_map_single L.pieces_nodup hC δ (fun q _ hq ↦ by simp [δ, hq])]
      simp [δ]
    have hw : (L.pieces.map w).sum = 1 := by
      by_cases ho : Odd (G.degree e)
      · -- only `pc e` carries a flag
        have he' := Tok e ⟨hH'e, ho⟩
        have hxe : x ∉ pc e := by
          intro hx
          obtain ⟨c, hc⟩ := pred_some e he' hx
          rw [hpe] at hc; cases hc
        rw [sum_map_single L.pieces_nodup (hpc e he').1 w]
        · simp only [w, flags, reduceCtorEq, if_false, zero_add, true_and, if_pos hxe]
          have hTe : T e := ⟨hH'e, ho⟩
          rcases (hpc e he').2 with hh | hl
          · have h1 : uh (pc e) = true := by
              rw [huh, decide_eq_true_iff]; exact ⟨e, hTe, hh, rfl⟩
            have h2 : ul (pc e) = false := by
              by_contra h2
              exact noBoth _ (hpc e he').1 hxe h1 (by simpa using h2)
            simp [h1, h2]
          · have h2 : ul (pc e) = true := by
              rw [hul, decide_eq_true_iff]; exact ⟨e, hTe, hl, rfl⟩
            have h1 : uh (pc e) = false := by
              by_contra h1
              exact noBoth _ (hpc e he').1 hxe (by simpa using h1) h2
            simp [h1, h2]
        · rintro ⟨p, b⟩ hq hne
          cases b
          · rw [w_open]
            by_cases hx : x ∉ p
            · rw [if_pos hx]
              have hu : uh p = false := by
                by_contra h
                exact hne (by rw [(flagE p hx (Or.inl (by simpa using h))).2])
              have hl : ul p = false := by
                by_contra h
                exact hne (by rw [(flagE p hx (Or.inr (by simpa using h))).2])
              simp [flags, hu, hl]
            · rw [if_neg hx]
          · rw [w_closed]; simp [ho]
      · -- only the cycle carries the extra edge
        rw [sum_map_single L.pieces_nodup hC w]
        · simp [w, ho]
        · rintro ⟨p, b⟩ hq hne
          cases b
          · rw [w_open]
            by_cases hx : x ∉ p
            · rw [if_pos hx]
              have hu : uh p = false := by
                by_contra h
                exact ho (flagE p hx (Or.inl (by simpa using h))).1.2
              have hl : ul p = false := by
                by_contra h
                exact ho (flagE p hx (Or.inr (by simpa using h))).1.2
              simp [flags, hu, hl]
            · rw [if_neg hx]
          · rw [w_closed, if_neg hne]
    have hlen₁ : ((L.pieces.map f).flatMap pieceEdges).length = #G.edgeFinset := by
      have h0 := L.length_flatMap
      rw [List.length_flatMap] at h0
      rw [List.flatMap_map, List.length_flatMap]
      have hs : (L.pieces.map fun q ↦ (pieceEdges (f q)).length + δ q).sum =
          (L.pieces.map fun q ↦ (pieceEdges q).length + w q).sum :=
        congrArg List.sum (List.map_congr_left hper)
      rw [List.sum_map_add, List.sum_map_add, hδ, hw] at hs
      rw [← h0]
      simpa using hs
    let L' : LDecomp G := ⟨L.pieces.map f, by
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact valid₁ q₀ hq₀, by
      refine nodup_of_cover (G := G) ?_ ?_ hlen₁
      · intro e' he'
        obtain ⟨q, hq, he'⟩ := List.mem_flatMap.mp he'
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact pieceEdges_subset (valid₁ q₀ hq₀) e' he'
      · intro e' he'
        obtain ⟨q, hq, he'⟩ := cover₁ e' he'
        exact List.mem_flatMap.mpr ⟨f q, List.mem_map_of_mem hq, he'⟩, by
      intro e' he'
      obtain ⟨q, hq, he'⟩ := cover₁ e' he'
      exact ⟨f q, List.mem_map_of_mem hq, he'⟩⟩
    have hL'len : L'.pieces.length = L.pieces.length := by simp [L']
    have hcyc : L'.ncyc + 1 = L.ncyc := by
      have h2 : ∀ q ∈ L.pieces, (f q).2 = (q.2 && decide (q ≠ (x :: m, true))) := by
        rintro ⟨p, b⟩ hq
        cases b
        · rw [f_open]
          simp only [Bool.false_and]
          by_cases hx : x ∈ p
          · rw [newOpen_of_mem _ _ hx]
          · rw [newOpen_of_not_mem _ _ hx]
            cases h1 : uh p <;> cases h2 : ul p
            · rfl
            · rfl
            · rfl
            · exact absurd (noBoth p hq hx h1 h2) id
        · by_cases hpC : (p, true) = (x :: m, true)
          · rw [hpC, f_C]; simp
          · rw [f_closed p hpC]; simp [hpC]
      have h3 : L'.ncyc = L.pieces.countP fun q ↦ q.2 && decide (q ≠ (x :: m, true)) := by
        simp only [LDecomp.ncyc, L', List.countP_map]
        exact List.countP_congr fun q hq ↦ by simp [Function.comp, h2 q hq]
      rw [h3]
      exact countP_add_one L.pieces_nodup hC _ rfl
    have := hmin L' hL'len
    omega
  /- 5. Both chains. -/
  have hr1 : ∀ b, pred b ≠ some a₁ := fun b ↦ notimg a₁ b (by rw [hE1]; exact List.mem_cons_self)
  have hr2 : ∀ b, pred b ≠ some a₂ := fun b ↦ notimg a₂ b (by rw [hE2]; simp)
  obtain ⟨N₁, e₁, he₁, hp₁, hall₁⟩ := chainEnd a₁ hr1
  obtain ⟨N₂, e₂, he₂, hp₂, hall₂⟩ := chainEnd a₂ hr2
  have hQ1 : IsPiece G (m ++ [x], false) := by
    refine ⟨?_, ?_, by simp; omega⟩
    · rw [List.nodup_append]
      exact ⟨hmnd, List.nodup_singleton x, by simp; exact fun a ha h ↦ hxm (h ▸ ha)⟩
    · have := hCch
      rw [List.cons_append] at this
      exact this.tail
  have hQ2 : IsPiece G (x :: m, false) := by
    refine ⟨hCnd, ?_, by simp; omega⟩
    exact (show (x :: m ++ (x :: m).take 1).IsChain G.Adj from hCch).left_of_append
  obtain ⟨h1e, h1m⟩ := key a₁ (m ++ [x]) (fun e ↦ m ++ [x, e]) ha₁m hadj1
    (by rw [hE1]; exact List.mem_cons_self) hQ1 (by rw [hE1])
    (fun e he hex ↦ by
      have hem : e ∉ m := fun h ↦ he (List.mem_cons_of_mem _ h)
      have hex' : e ≠ x := hex.ne
      refine ⟨⟨?_, ?_, by simp⟩, ?_⟩
      · rw [show m ++ [x, e] = (m ++ [x]) ++ [e] by simp, List.nodup_append]
        refine ⟨hQ1.1, List.nodup_singleton e, ?_⟩
        simp only [List.mem_append, List.mem_singleton]
        rintro a (ha | rfl) b rfl rfl
        · exact hem ha
        · exact hex' rfl
      · rw [show m ++ [x, e] = (m ++ [x]) ++ [e] by simp, List.isChain_append]
        refine ⟨hQ1.2.1, List.isChain_singleton e, ?_⟩
        intro a ha b hb
        have : (m ++ [x]).getLast? = some x := by simp
        rw [this] at ha
        cases ha; cases hb
        exact hex.symm
      · rw [show m ++ [x, e] = (m ++ [x]) ++ [e] by simp, edgesOf_concat]
        have : (m ++ [x]).getLast? = some x := by simp
        rw [this, Sym2.eq_swap]
        exact List.perm_append_singleton _ _)
    N₁ e₁ he₁ hp₁ hall₁
  obtain ⟨h2e, h2m⟩ := key a₂ (x :: m) (fun e ↦ e :: x :: m) ha₂m hadj2
    (by rw [hE2]; simp) hQ2 (by rw [hE2]; exact List.perm_append_singleton _ _)
    (fun e he hex ↦ by
      refine ⟨⟨List.nodup_cons.mpr ⟨he, hCnd⟩, List.isChain_cons_cons.mpr ⟨hex, hQ2.2.1⟩,
        by simp⟩, ?_⟩
      exact List.Perm.refl _)
    N₂ e₂ he₂ hp₂ hall₂
  refine ⟨e₁, e₂, ?_, h1m, h2m, adjIt a₁ hadj1 N₁ e₁ he₁, adjIt a₂ hadj2 N₂ e₂ he₂, h1e, h2e⟩
  intro h
  subst h
  exact ha12 (J N₁ N₂ a₁ a₂ e₁ hr1 hr2 he₁ he₂).2

end Gallai
