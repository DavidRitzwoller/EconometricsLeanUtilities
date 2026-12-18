module

import ELU.Probability.IndependentVariance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Independent conditional variance with positive actual variance

The information variable is constant and the treatment has Gaussian variance 9.
The examples discharge independence, measurability, and strict variance positivity.
The final comparison removes an actual conditional-variance weight from a
concrete integral inequality.
-/

open ELU MeasureTheory ProbabilityTheory

example : condVar (MeasurableSpace.comap (fun _ : ℝ ↦ ()) inferInstance)
    (fun x ↦ x) (gaussianReal 2 9) =ᵐ[gaussianReal 2 9] fun _ ↦ 9 := by
  simpa using condVar_eq_variance_of_indep (gaussianReal 2 9)
    (fun x ↦ x) (fun _ ↦ ()) measurable_id measurable_const
    (indepFun_const_right _ ())

example : 0 < variance (fun x : ℝ ↦ x) (gaussianReal 2 9) := by simp

example : (∫ _ : ℝ, (2 : ℝ) ∂gaussianReal 2 9) ≤
    ∫ _ : ℝ, (3 : ℝ) ∂gaussianReal 2 9 := by
  have hv := condVar_eq_variance_of_indep (gaussianReal 2 9)
    (fun x ↦ x) (fun _ ↦ ()) measurable_id measurable_const
    (indepFun_const_right _ ())
  have he (c : ℝ) : (∫ x : ℝ, condVar
      (MeasurableSpace.comap (fun _ : ℝ ↦ ()) inferInstance)
      (fun y ↦ y) (gaussianReal 2 9) x * c ∂gaussianReal 2 9) = 9 * c := by
    calc
      _ = ∫ _ : ℝ, (9 : ℝ) * c ∂gaussianReal 2 9 := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        rw [hx]
        simp
      _ = _ := by simp
  have hb : (∫ x : ℝ, condVar
      (MeasurableSpace.comap (fun _ : ℝ ↦ ()) inferInstance)
      (fun y ↦ y) (gaussianReal 2 9) x * 2 ∂gaussianReal 2 9) ≤
      1 * ∫ x : ℝ, condVar
        (MeasurableSpace.comap (fun _ : ℝ ↦ ()) inferInstance)
        (fun y ↦ y) (gaussianReal 2 9) x * 3 ∂gaussianReal 2 9 := by
    rw [he 2, he 3]
    norm_num
  simpa only [one_mul] using between_comparison_of_indep (gaussianReal 2 9)
    (fun x ↦ x) (fun _ ↦ ()) measurable_id measurable_const
    (indepFun_const_right _ ()) (fun _ ↦ 2) (fun _ ↦ 3) 1 (by simp) hb
