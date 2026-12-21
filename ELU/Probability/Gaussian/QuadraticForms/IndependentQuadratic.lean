/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.GaussianQuadratic
public import ELU.Asymptotics.ModerateDeviations.SectionBounds
import Mathlib.Tactic.FieldSimp

/-!
# Random quadratic forms under independent screening

The estimate is conditional on a random matrix. With a strict tail
event the statement includes a zero conditional variance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix
namespace ELU
variable {Ω E F I : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F} {K : ℝ}

/-- Integrate a uniform upper bound for sections. -/
theorem indep_section_le (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (p : E × F → Prop) (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ x ∂μ.map X, μ.real {ω | p (x, Y ω)} ≤ K) :
    μ.real {ω | p (X ω, Y ω)} ≤ K := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  obtain ⟨hf, he⟩ := indep_section_integral hx hy hi p hp
  rw [he]
  exact (integral_mono_ae hf (integrable_const K) h).trans_eq (by simp)

theorem chebyshev_sd {Z : Ω → ℝ} (h : MemLp Z 2 μ) (hk : 0 < K) :
    μ.real {ω | K * √(Var[Z; μ]) < |Z ω - μ[Z]|} ≤ 1 / K ^ 2 := by
  rcases (variance_nonneg Z μ).eq_or_lt with hv | hv
  · have he : μ {ω | K * √(Var[Z; μ]) < |Z ω - μ[Z]|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_eq_integral_of_variance_eq_zero h hv.symm] with ω hω
      simp [hω, hv.symm]
    rw [measureReal_def, he, ENNReal.toReal_zero]
    positivity
  have ht := meas_ge_le_variance_div_sq h (mul_pos hk (sqrt_pos.mpr hv))
  refine le_trans (measureReal_mono (fun ω (hw : K * √(Var[Z; μ]) < |Z ω - μ[Z]|) ↦
    hw.le)) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity), mul_pow, sq_sqrt hv.le]
  field_simp

variable [Fintype I] {Z : Ω → I → ℝ} {M : Matrix I I ℝ}

/-- Conditional trace and conditional standard deviation for an independently
chosen symmetric matrix. The matrix may depend on arbitrary measurable data. -/
theorem GaussianVector.independent_quadratic_tail (h : GaussianVector μ Z M)
    (hx : AEMeasurable X μ) (hi : IndepFun X Z μ)
    (A : E → Matrix I I ℝ) (ha : ∀ i j, Measurable (fun x ↦ A x i j))
    (hs : ∀ x i j, A x i j = A x j i) (hm : ∀ i j, M i j = M j i) (hk : 0 < K) :
    μ.real {ω | K * √(2 * (A (X ω) * M * A (X ω) * M).trace) <
      |quadraticValue (A (X ω)) (Z ω) - (A (X ω) * M).trace|} ≤ 1 / K ^ 2 := by
  let p := fun z : E × (I → ℝ) ↦ K * √(2 * (A z.1 * M * A z.1 * M).trace) <
    |quadraticValue (A z.1) z.2 - (A z.1 * M).trace|
  have hp : MeasurableSet {z | p z} := by
    simp only [p, quadraticValue, trace, diag_apply, Matrix.mul_apply]
    apply measurableSet_lt <;> fun_prop
  apply indep_section_le hx h.joint.aemeasurable hi p hp
  filter_upwards with x
  have ht := chebyshev_sd (h.quadratic_moments (A x) 2 (by simp)) hk
  rw [h.quadratic_mean _ hm, h.quadratic_variance _ (hs x) hm] at ht
  exact ht

end ELU
