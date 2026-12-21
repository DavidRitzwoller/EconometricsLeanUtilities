/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniqueness for real Laplace transforms

Separate two finite measures by the one-dimensional analytic extensions
along their continuous linear functionals. The signed version is useful
for orthogonality in a real Hilbert space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ELU

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A finite measure on a separable real Banach space with finite Laplace
transform on the dual is determined by that transform. -/
theorem measure_eq_of_laplace
    (hi : ∀ L : StrongDual ℝ E, Integrable (fun x ↦ exp (L x)) μ)
    (he : ∀ L : StrongDual ℝ E, (∫ x, exp (L x) ∂μ) = ∫ x, exp (L x) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hm : mgf L μ = mgf L ν := by
    funext t
    exact he (t • L)
  have ht : integrableExpSet L μ = Set.univ := by
    exact Set.eq_univ_of_forall fun t ↦ hi (t • L)
  have hz := congrFun hm 0
  rw [mgf_zero', mgf_zero'] at hz
  have h0 : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff,
      ← measureReal_eq_zero_iff, hz]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    ← complexMGF_mul_I L.measurable.aemeasurable, ← complexMGF_mul_I L.measurable.aemeasurable]
  exact eqOn_complexMGF_of_mgf' hm h0 (by simp [ht])

/-- Signed uniqueness with square-integrable density and test functions. -/
theorem ae_zero_of_laplace {g : E → ℝ} (hg : MemLp g 2 μ)
    (hi : ∀ L : StrongDual ℝ E, MemLp (fun x ↦ exp (L x)) 2 μ)
    (he : ∀ L : StrongDual ℝ E, (∫ x, g x * exp (L x) ∂μ) = 0) :
    g =ᵐ[μ] 0 := by
  let f (x : E) := ‖g x‖
  let k (x : E) := ‖g x‖ + g x
  have hf : MemLp f 2 μ := hg.norm
  have hk : MemLp k 2 μ := hf.add hg
  have hfn (x) : 0 ≤ f x := norm_nonneg _
  have hkn (x) : 0 ≤ k x := neg_le_iff_add_nonneg.mp (neg_le_abs _)
  have fm := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have km := hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have := isFiniteMeasure_withDensity_ofReal (hf.integrable (by norm_num)).2
  have := isFiniteMeasure_withDensity_ofReal (hk.integrable (by norm_num)).2
  have hu : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (k x)) := by
    refine measure_eq_of_laplace (fun L ↦ ?_) fun L ↦ ?_
    · rw [integrable_withDensity_iff_integrable_smul₀' fm (by simp)]
      simp only [ENNReal.toReal_ofReal (hfn _), smul_eq_mul]
      exact hf.integrable_mul (hi L)
    · rw [integral_withDensity_eq_integral_toReal_smul₀ fm (by simp),
        integral_withDensity_eq_integral_toReal_smul₀ km (by simp)]
      simp only [ENNReal.toReal_ofReal (hfn _), ENNReal.toReal_ofReal (hkn _), smul_eq_mul,
        k, f, add_mul]
      have hfa : Integrable (fun x ↦ ‖g x‖ * exp (L x)) μ := hf.integrable_mul (hi L)
      have hga : Integrable (fun x ↦ g x * exp (L x)) μ := hg.integrable_mul (hi L)
      rw [integral_add hfa hga, he, add_zero]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite fm km).mp hu] with x hx
  have h := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal (hfn _), ENNReal.toReal_ofReal (hkn _), f, k] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

end ELU
