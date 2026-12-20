module

import ELU.Probability.UStatistic
import Mathlib.Tactic.NormNum

open ELU Finset MeasureTheory ProbabilityTheory

-- An asymmetric directed kernel on three observations. Each value appears twice.
example : uStatisticTwo (fun p : ℝ × ℝ ↦ p.1 ^ 2) (fun i : Fin 3 ↦ i.val + (1 : ℝ)) =
    14 / 3 := by
  have hp : (univ : Finset (Fin 3)).offDiag =
      {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by decide
  norm_num [uStatisticTwo, hp]

-- For two observations the variance is exactly the single-pair variance.
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]
    (X : Fin 2 → Ω → E) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = ν) (f : E × E → ℝ) (hf : Measurable f)
    (hs : ∀ x y, f (x, y) = f (y, x)) (h2 : MemLp f 2 (ν.prod ν)) :
    variance (fun ω ↦ uStatisticTwo f (fun i ↦ X i ω)) μ = variance f (ν.prod ν) := by
  have h := (uStatisticTwo_moments (n := 2) le_rfl X hm hi hl f hf hs h2).2.2
  norm_num at h
  exact h
