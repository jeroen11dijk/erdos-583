import Gallai.CactusUpper
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Sanity checks

The definitions are not vacuous: the triangle's edge set is a cycle set, and the path on 5
vertices has path number 1 (by the forest theorem).
-/

namespace Gallai

open SimpleGraph

/-- The triangle `0 – 1 – 2 – 0` is a cycle of `K₃`. -/
example : (⊤ : SimpleGraph (Fin 3)).edgeFinset ∈ cycleSets (⊤ : SimpleGraph (Fin 3)) := by
  apply mem_cycleSets.mpr
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))
  refine ⟨0, c, ?_, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], by decide⟩
    rw [Walk.isTrail_def]; decide
  · decide

/-- The path on 5 vertices splits into one path. -/
example : pathNumber (pathGraph 5) = 1 := by
  rw [pathNumber_forest _ (isAcyclic_pathGraph 5)]
  decide

end Gallai
