import ELU.Asymptotics.NormalApproximation.CharacteristicComparison
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory Real

-- The standard Gaussian has unit second moment, so its third absolute
-- moment is at least one. It bounds the cubic Taylor remainder.
example {t : ℝ} (ht : 0 ≤ t) :
    let μ := gaussianReal 0 1
    let r := ∫ x, |x| ^ 3 ∂μ
    1 ≤ r ∧ ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ ≤ r * t ^ 3 / 2 := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 3 (by simp)
  have hv : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h' := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h'
    simpa only [sub_zero, NNReal.coe_one] using h'
  have hr := sqrt_second_cube_le_third h
  have he := charFun_quadratic_error h integral_id_gaussianReal ht
  simpa only [id_eq, hv, sqrt_one, one_pow, Measure.map_id, Complex.ofReal_one, one_mul]
    using And.intro hr he

-- A nonidentical family may include zero coordinates. Here one
-- standard Gaussian gives the one-variable specialization of the
-- product bound, including its Gaussian damping term.
example {t : ℝ} (ht : 0 ≤ t) :
    let μ := gaussianReal 0 1
    let r := ∫ x, |x| ^ 3 ∂μ
    ‖charFun μ t - (exp (-1 * t ^ 2 / 2) : ℂ)‖ ≤
      exp (-1 * t ^ 2 / 2 + r * t ^ 3) * (4 * (r * t ^ 3)) := by
  have hi : iIndepFun (fun _ : Fin 1 ↦ (id : ℝ → ℝ)) (gaussianReal 0 1) :=
    iIndepFun.of_subsingleton
  have h3 := memLp_id_gaussianReal' (μ := 0) (v := 1) 3 (by simp)
  have hv : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h' := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h'
    simpa only [sub_zero, NNReal.coe_one] using h'
  have he := charFun_sum_gaussian_error hi (fun _ ↦ h3) (fun _ ↦ integral_id_gaussianReal) ht
  simpa [hv, show (fun x : ℝ ↦ x) = id from rfl] using he
