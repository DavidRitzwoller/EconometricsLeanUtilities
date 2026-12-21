import ELU.Analysis.Series.WeightedExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open MeasureTheory ELU Real

-- The weight is the perturbation itself, with values in [0,1].
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hm : Measurable R) (hp : ∀ ω, 0 ≤ R ω) (hu : ∀ ω, R ω ≤ 1) :
    (∫ ω, R ω * (1 + R ω ^ 2) * exp ((1 / (8 * exp 1)) * R ω) ∂μ) ≤
      2 * (1 + 4 * exp 2) := by
  have hr : AllMoments μ R := (allMoments_const 1).of_abs_le hm.aestronglyMeasurable
    (.of_forall fun ω ↦ (abs_of_nonneg (hp ω)).trans_le (hu ω))
  have he (n : ℕ) : (∫ ω, R ω * R ω ^ n ∂μ) ≤ 1 * (1 * (n : ℝ)) ^ n := by
    refine (integral_mono ((hr.mul (hr.pow n)).integrable) (integrable_const (1 : ℝ))
      (fun ω ↦ (mul_le_mul (hu ω) (pow_le_one₀ (hp ω) (hu ω) (n := n))
        (pow_nonneg (hp ω) n) zero_le_one).trans_eq (one_mul _))).trans ?_
    rw [integral_const, probReal_univ, one_smul, one_mul, one_mul]
    cases n with
    | zero => simp
    | succ n => exact one_le_pow₀ (by simp)
  have hb : 4 * exp 1 * 1 * (1 / (8 * exp 1)) ≤ 1 / 2 := by
    field_simp
    norm_num
  simpa using (weighted_exponential_remainder hr hr hp hp one_pos.le one_pos.le
    (by positivity) hb 1 he).2
