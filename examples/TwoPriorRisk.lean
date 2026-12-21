import ELU.Statistics.Decision.TwoPriorRisk
import Mathlib.Tactic.NormNum

open ELU MeasureTheory Real
open scoped ENNReal

-- The zero estimator has relative error exactly one for every positive target.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) : relativeRMSE μ (fun _ ↦ 0) a = 1 := by
  rw [relativeRMSE_eq ha (integrable_const _), integral_const, probReal_univ, one_smul,
    zero_sub, neg_sq, Real.sqrt_sq ha.le, div_self ha.ne', ENNReal.ofReal_one]

-- With no information to distinguish targets one and three, no measurable
-- estimator can have relative risk below one sixth in both populations.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 / 6) ≤ minimaxRMSE (fun _ : Bool ↦ μ) (fun x ↦ if x then 3 else 1) := by
  let F : Bool → ℝ := fun x ↦ if x then 3 else 1
  have hf (x) : 0 < F x ∧ F x ≤ 3 := by cases x <;> norm_num [F]
  have h0 : 1 - (0 : ℝ) ≤ (Measure.dirac false).real {x | F x ≤ 2 - 1} := by
    norm_num [F, measureReal_def]
  have h1 : 1 - (0 : ℝ) ≤ (Measure.dirac true).real {x | 2 + 1 ≤ F x} := by
    norm_num [F, measureReal_def]
  have ht := minimaxRMSE_twoPrior (P := fun _ : Bool ↦ μ) (α := 0) (p := 1 / 4)
    (fun _ _ ↦ measurable_const) (measurable_of_finite F) hf zero_lt_one h0 h1
    (by intros; simp) (by norm_num) (by norm_num)
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [hs] at ht
  convert ht using 2
  norm_num
