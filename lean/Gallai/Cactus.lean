import Gallai.Decomposition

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

/-! ## Lower bound -/

/-- **Lower bound** (paper: "Lower bound", steps 1–3). Holds for every graph, cactus or not:
each odd vertex is an end, and each hanging cycle forces two ends on its own degree-2
vertices. (A lone cycle has no vertex of degree `≥ 3`, so `h = 0` there and no exclusion
is needed.) -/
theorem le_pathNumber : oddCount G / 2 + hangingCount G ≤ pathNumber G := by
  sorry

/-! ## Upper bound -/

/-- **Upper bound** (paper: "Upper bound"): the free-break construction. -/
theorem pathNumber_le_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ oddCount G / 2 + hangingCount G := by
  sorry

/-- **Cactus theorem.** -/
theorem pathNumber_cactus (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G = oddCount G / 2 + hangingCount G :=
  le_antisymm (pathNumber_le_cactus hG hne) le_pathNumber

/-- **Corollary**: cacti satisfy Gallai's bound `p ≤ ⌈n/2⌉` (in fact `p ≤ n/2`). -/
theorem pathNumber_cactus_le_half (hG : IsCactus G) (hne : G.edgeFinset ∉ cycleSets G) :
    pathNumber G ≤ Fintype.card V / 2 := by
  sorry

end Gallai
