import ELU.Statistics.Selection.MeasurableOptimizer
import Mathlib.Tactic.NormNum

open ELU

-- The two upper scores tie and the last of them wins, even
-- when the final index of the grid has a strictly lower score.
example : lastMax (fun i : Fin 4 ↦ if i = 3 then (0 : ℝ) else 1) = 2 := by
  rw [lastMax_eq_iff]
  constructor
  · intro i
    split <;> norm_num
  · intro i hi
    have : i = 3 := by omega
    norm_num [this]

-- The same tie rule applies to minimizing absolute values.
example {Ω : Type*} [MeasurableSpace Ω] {s : Ω → Fin 4 → ℝ}
    (hs : ∀ i, Measurable (fun ω ↦ s ω i)) :
    Measurable (fun ω ↦ lastMin (fun i ↦ |s ω i|)) := by
  apply measurable_lastMin
  intro i
  exact (continuous_abs.measurable.comp (hs i))
