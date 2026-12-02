import Gallai.Transitions

/-!
# The converse of the transition theorem

`Transitions.pathNumber_le`: pairings with two breaks on every cycle give a decomposition
into `freeCount / 2` paths. Here the converse: **every** path decomposition `D` comes from
such pairings (`ofDecomposition D`: pair the two edges of a path at each inner vertex).
* `ofDecomposition_twoBreaks`: every cycle has two breaks (else one path would contain the
  whole cycle, `IsPath.not_contains_cycle`);
* `freeCount_ofDecomposition_le`: the unpaired ends are path ends, at most `2 · #paths`.

Together (`pathNumber_eq`): `p(G)` is exactly the least `freeCount / 2` over pairings with
two breaks on every cycle. So Gallai's conjecture is a statement about pairings alone.
-/

set_option linter.unusedSectionVars false

namespace Gallai

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace PathDecomposition

variable (D : PathDecomposition G)

/-- An edge lies on only one path of a decomposition. -/
theorem eq_of_mem {P P' : GPath G} (hP : P ∈ D.paths) (hP' : P' ∈ D.paths) {e : Sym2 V}
    (he : e ∈ P.walk.edges) (he' : e ∈ P'.walk.edges) : P = P' := by
  by_contra hne
  have hpw := (List.nodup_flatMap.mp D.nodup).2
  have : Std.Symm (Function.onFun List.Disjoint fun P : GPath G ↦ P.walk.edges) :=
    ⟨fun _ _ h ↦ h.symm⟩
  exact hpw.forall hP hP' hne he he'

/-- An edge of `G` lies on some path. -/
theorem exists_mem {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ P ∈ D.paths, e ∈ P.walk.edges :=
  D.covers e he

end PathDecomposition

/-- The pairings of a decomposition: at an inner vertex of a path, pair its two path edges. -/
def ofDecomposition (D : PathDecomposition G) : Transitions G where
  r v a b := a ≠ b ∧ ∃ P ∈ D.paths, a ∈ P.walk.edges ∧ b ∈ P.walk.edges ∧ v ∈ a ∧ v ∈ b ∧
    v ≠ P.s ∧ v ≠ P.t
  symm := by
    rintro v a b ⟨hne, P, hP, ha, hb, hva, hvb, hs, ht⟩
    exact ⟨hne.symm, P, hP, hb, ha, hvb, hva, hs, ht⟩
  inc := by
    rintro v a b ⟨-, P, -, ha, -, hva, -⟩
    exact ⟨P.walk.edges_subset_edgeSet ha, hva⟩
  ne := fun h ↦ h.1
  uniq := by
    rintro v a b c ⟨hab, P, hP, ha, hb, hva, hvb, -⟩ ⟨hac, P', hP', ha', hc, -, hvc, -⟩
    obtain rfl := D.eq_of_mem hP hP' ha ha'
    rcases P.isPath.mem_pair_of_inner ha hb hc hab hva hvb hvc with h | h
    · exact absurd h.symm hac
    · exact h.symm

/-! ### Unpaired ends are path ends -/

/-- An unpaired edge at `v` lies on a path that ends at `v`. -/
theorem exists_end_of_mem_freeAt (D : PathDecomposition G) {v : V} {f : Sym2 V}
    (hf : f ∈ (ofDecomposition D).freeAt v) :
    ∃ P ∈ D.paths, f ∈ P.walk.edges ∧ v ∈ f ∧ (v = P.s ∨ v = P.t) := by
  obtain ⟨⟨hfE, hvf⟩, hfree⟩ := (Transitions.mem_freeAt _).mp hf
  obtain ⟨P, hP, hfP⟩ := D.covers f hfE
  refine ⟨P, hP, hfP, hvf, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨e₁, h₁, e₂, h₂, hne, hu₁, hu₂⟩ :=
    P.isPath.two_edges_inner (mem_support_of_mem_edge hfP hvf) h.1 h.2
  rcases P.isPath.mem_pair_of_inner h₁ h₂ hfP hne hu₁ hu₂ hvf with rfl | rfl
  · exact hfree e₂ ⟨hne, P, hP, h₁, h₂, hu₁, hu₂, h.1, h.2⟩
  · exact hfree e₁ ⟨hne.symm, P, hP, h₂, h₁, hu₂, hu₁, h.1, h.2⟩

/-- The path edges at `v` on paths that end at `v`. -/
def endEdges (D : PathDecomposition G) (v : V) : List (Sym2 V) :=
  D.paths.flatMap fun P ↦ if v = P.s ∨ v = P.t then P.walk.edges.filter (fun e ↦ v ∈ e) else []

theorem card_freeAt_ofDecomposition_le (D : PathDecomposition G) (v : V) :
    #((ofDecomposition D).freeAt v) ≤ (endEdges D v).length := by
  refine (card_le_card fun f hf ↦ ?_).trans (List.toFinset_card_le _)
  obtain ⟨P, hP, hfP, hvf, hend⟩ := exists_end_of_mem_freeAt D hf
  rw [List.mem_toFinset, endEdges, List.mem_flatMap]
  exact ⟨P, hP, by rw [if_pos hend, List.mem_filter]; exact ⟨hfP, by simpa using hvf⟩⟩

/-- A path has at most one edge at each of its ends. -/
theorem length_endEdges_le (D : PathDecomposition G) (v : V) :
    (endEdges D v).length ≤
      (D.paths.map fun P ↦ (if v = P.s then 1 else 0) + (if v = P.t then 1 else 0)).sum := by
  rw [endEdges, List.length_flatMap]
  apply List.sum_le_sum
  intro P _
  by_cases h : v = P.s ∨ v = P.t
  · rw [if_pos h, ← List.countP_eq_length_filter]
    by_cases hs : v = P.s
    · have := P.isPath.countP_le_start v; rw [if_pos hs] at this; rw [if_pos hs]; omega
    · have ht : v = P.t := h.resolve_left hs
      have := P.isPath.countP_le_end v; rw [if_pos ht] at this; rw [if_pos ht]; omega
  · rw [if_neg h]; simp

theorem sum_list_comm {α : Type*} (l : List α) (g : V → α → ℕ) :
    ∑ v, (l.map (g v)).sum = (l.map fun a ↦ ∑ v, g v a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- **At most two unpaired ends per path.** -/
theorem freeCount_ofDecomposition_le (D : PathDecomposition G) :
    (ofDecomposition D).freeCount ≤ 2 * D.paths.length := by
  calc (ofDecomposition D).freeCount
      = ∑ v, #((ofDecomposition D).freeAt v) := rfl
    _ ≤ ∑ v, (D.paths.map fun P ↦ (if v = P.s then 1 else 0) + (if v = P.t then 1 else 0)).sum :=
        Finset.sum_le_sum fun v _ ↦ (card_freeAt_ofDecomposition_le D v).trans (length_endEdges_le D v)
    _ = 2 * D.paths.length := by
        rw [sum_list_comm]
        simp [Finset.sum_add_distrib, List.map_const', mul_comm]

/-! ### Every cycle has two breaks -/

/-- A cycle has at most two edges at a vertex, so two different ones at `w` are all of them. -/
theorem _root_.SimpleGraph.Walk.IsCycle.mem_pair {G : SimpleGraph V} {u w : V} {c : G.Walk u u}
    (hc : c.IsCycle) {e₁ e₂ e : Sym2 V} (h₁ : e₁ ∈ c.edges) (h₂ : e₂ ∈ c.edges)
    (he : e ∈ c.edges) (hne : e₁ ≠ e₂) (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) (hw : w ∈ e) :
    e = e₁ ∨ e = e₂ := by
  by_contra hcon
  push Not at hcon
  have := card_le_countP hc.edges_nodup (fun e ↦ w ∈ e) {e, e₁, e₂} (by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp_all)
  rw [card_insert_of_notMem (by simp [hcon.1, hcon.2]), card_pair hne] at this
  have := hc.countP_le_two w
  omega

/-- At a vertex that is not a break, the two cycle edges lie on the same path. -/
theorem link_of_not_break (D : PathDecomposition G) {u w : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hw : ¬ (ofDecomposition D).IsBreak c w) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ c.edges) (h₂ : e₂ ∈ c.edges) (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂)
    {P : GPath G} (hP : P ∈ D.paths) (hP₁ : e₁ ∈ P.walk.edges) : e₂ ∈ P.walk.edges := by
  unfold Transitions.IsBreak at hw
  push Not at hw
  obtain ⟨g₁, hg₁, g₂, hg₂, hgne, hwg₁, hwg₂, -, Q, hQ, hQ₁, hQ₂, -⟩ := hw
  have hin : ∀ e, e ∈ c.edges → w ∈ e → e ∈ Q.walk.edges := fun e he hwe ↦ by
    rcases hc.mem_pair hg₁ hg₂ he hgne hwg₁ hwg₂ hwe with rfl | rfl
    · exact hQ₁
    · exact hQ₂
  obtain rfl := D.eq_of_mem hP hQ hP₁ (hin e₁ h₁ hw₁)
  exact hin e₂ h₂ hw₂

/-- Walking along a path `q` to `y`, starting from an edge `e` at its start: if consecutive
edges are linked at every vertex except `y`, all edges of `q` share `e`'s property `E`. -/
theorem edges_of_link {S E : Sym2 V → Prop} {x y : V} (q : G.Walk x y)
    (hlink : ∀ w, w ≠ y → ∀ e₁ e₂, S e₁ → S e₂ → e₁ ≠ e₂ → w ∈ e₁ → w ∈ e₂ → E e₁ → E e₂) :
    q.IsPath → ∀ e, (e :: q.edges).Nodup → S e →
      (∀ f ∈ q.edges, S f) → x ∈ e → E e → ∀ f ∈ q.edges, E f := by
  induction q with
  | nil => simp
  | @cons x x' y h q ih =>
    intro hq e hnd hSe hS hxe hEe
    rw [Walk.cons_isPath_iff] at hq
    have hxy : x ≠ y := fun hxy ↦ hq.2 (hxy ▸ q.end_mem_support)
    rw [Walk.edges_cons] at hnd hS
    have hef : e ≠ s(x, x') := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hEf : E s(x, x') :=
      hlink x hxy e _ hSe (hS _ List.mem_cons_self) hef hxe (Sym2.mem_mk_left x x') hEe
    intro f hf
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hEf
    · exact ih hlink hq.1 _ (List.nodup_cons.mp hnd).2 (hS _ List.mem_cons_self)
        (fun g hg ↦ hS g (List.mem_cons_of_mem _ hg)) (Sym2.mem_mk_right x x') hEf f hf

/-- **Every cycle has two breaks** under the pairings of a decomposition. -/
theorem ofDecomposition_twoBreaks (D : PathDecomposition G) :
    (ofDecomposition D).TwoBreaks := by
  intro u c hc
  by_contra hno
  -- at most one break `b`
  have key : ∃ b ∈ c.support, ∀ w ∈ c.support, w ≠ b → ¬ (ofDecomposition D).IsBreak c w := by
    by_cases h : ∃ b ∈ c.support, (ofDecomposition D).IsBreak c b
    · obtain ⟨b, hb, hbb⟩ := h
      exact ⟨b, hb, fun w hw hwb hwbr ↦ hno ⟨w, hw, b, hb, hwb, hwbr, hbb⟩⟩
    · push Not at h
      exact ⟨u, c.start_mem_support, fun w hw _ ↦ h w hw⟩
  obtain ⟨b, hb, hnb⟩ := key
  have hlink : ∀ w, w ≠ b → ∀ e₁ e₂, e₁ ∈ c.edges → e₂ ∈ c.edges → e₁ ≠ e₂ → w ∈ e₁ →
      w ∈ e₂ → ∀ P ∈ D.paths, e₁ ∈ P.walk.edges → e₂ ∈ P.walk.edges :=
    fun w hwb e₁ e₂ h₁ h₂ hne hw₁ hw₂ P hP hP₁ ↦
      link_of_not_break D hc (hnb w (mem_support_of_mem_edge h₁ hw₁) hwb) h₁ h₂ hw₁ hw₂ hP hP₁
  -- start the cycle at `b`
  have hc' : (c.rotate b hb).IsCycle := (Walk.isCycle_rotate hb).mpr hc
  have hmem : ∀ e, e ∈ (c.rotate b hb).edges ↔ e ∈ c.edges :=
    fun e ↦ (c.rotate_edges b hb).mem_iff
  generalize c.rotate b hb = c' at hc' hmem
  cases c' with
  | nil => exact Walk.IsCycle.not_of_nil hc'
  | @cons _ v _ h q =>
    have hq := ((Walk.cons_isCycle_iff q h).mp hc').1
    obtain ⟨P, hP, hbv⟩ := D.covers s(b, v) h
    have hall := edges_of_link (S := (· ∈ c.edges)) (E := (· ∈ P.walk.edges)) q
      (fun w hwb e₁ e₂ h₁ h₂ hne hw₁ hw₂ hE ↦ hlink w hwb e₁ e₂ h₁ h₂ hne hw₁ hw₂ P hP hE)
      hq s(b, v) (by simpa using hc'.edges_nodup) ((hmem _).mp (by simp))
      (fun f hf ↦ (hmem f).mp (by simp [hf])) (Sym2.mem_mk_right b v) hbv
    refine P.isPath.not_contains_cycle hc' fun e he ↦ ?_
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hbv
    · exact hall e he

/-! ### The path number as a pairing problem -/

/-- Some pairings with two breaks per cycle reach the path number exactly. -/
theorem exists_transitions_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount / 2 = pathNumber G := by
  obtain ⟨D, hD⟩ := pathNumber_spec (G := G)
  refine ⟨ofDecomposition D, ofDecomposition_twoBreaks D, le_antisymm ?_ ?_⟩
  · have := freeCount_ofDecomposition_le D
    omega
  · exact (ofDecomposition D).pathNumber_le (ofDecomposition_twoBreaks D)

/-- **`p(G)` is the least `(unpaired ends) / 2` over pairings with two breaks on every
cycle.** Gallai's conjecture is thus a pure statement about pairings at vertices. -/
theorem pathNumber_isLeast (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast {k | ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount / 2 = k} (pathNumber G) := by
  refine ⟨exists_transitions_eq G, ?_⟩
  rintro k ⟨T, hT, rfl⟩
  exact T.pathNumber_le hT

/-- `p(G) ≤ k` iff some pairings with two breaks per cycle leave at most `2k + 1` unpaired
ends. With `k = ⌈n/2⌉` this is Gallai's conjecture for `G` in pairing form. -/
theorem pathNumber_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    pathNumber G ≤ k ↔ ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount ≤ 2 * k + 1 := by
  constructor
  · intro h
    obtain ⟨T, hT, hTk⟩ := exists_transitions_eq G
    exact ⟨T, hT, by omega⟩
  · rintro ⟨T, hT, hTk⟩
    have := T.pathNumber_le hT
    omega

/-- **Gallai's conjecture for one graph**, in pairing form: `p(G) ≤ ⌈n/2⌉` iff there are
pairings with two breaks per cycle and at most `2⌈n/2⌉ + 1` unpaired ends. -/
theorem gallai_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G ≤ (Fintype.card V + 1) / 2 ↔
      ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount ≤ 2 * ((Fintype.card V + 1) / 2) + 1 :=
  pathNumber_le_iff G _

end Gallai
