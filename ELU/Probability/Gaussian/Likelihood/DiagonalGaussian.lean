/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianVector
public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceDensity
public import ELU.Probability.Moments.AllMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diagonal normal laws and their log likelihood ratios
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] {v u : I → ℝ}

/-- Independent centered coordinates with real variance parameters. -/
noncomputable abbrev diagonalNormal (v : I → ℝ) : Measure (I → ℝ) :=
  Measure.pi fun i ↦ zeroNormal (v i)

theorem gaussianVector_diagonal [DecidableEq I] (hv : ∀ i, 0 ≤ v i) :
    GaussianVector (diagonalNormal v) id (diagonal v) := by
  have : IsGaussian (diagonalNormal v) := isGaussian_pi _
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_, ?_⟩
  · intro i
    simp only [id_eq, diagonalNormal, zeroNormal, integral_eval, integral_id_gaussianReal]
  · intro i j
    have hm (k : I) : MemLp (id : ℝ → ℝ) 2 (zeroNormal (v k)) :=
      memLp_id_gaussianReal' 2 (by simp)
    simpa only [diagonalNormal, zeroNormal, id_eq, covariance_self aemeasurable_id,
      variance_id_gaussianReal, Real.coe_toNNReal _ (hv i), Matrix.diagonal_apply] using
      covariance_pi_eval (fun k ↦ zeroNormal (v k)) id id i j (hm i) (hm j)

/-- Log likelihood ratio from variances v to variances u. -/
noncomputable def diagonalLogRatio (v u x : I → ℝ) : ℝ :=
  ∑ i, varianceLogRatio 1 (v i) (u i) (x i ^ 2)

theorem measurable_diagonalLogRatio (v u : I → ℝ) : Measurable (diagonalLogRatio v u) := by
  unfold diagonalLogRatio varianceLogRatio
  fun_prop

theorem diagonalNormal_change (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i) :
    diagonalNormal u = (diagonalNormal v).withDensity
      (fun x ↦ ENNReal.ofReal (exp (diagonalLogRatio v u x))) := by
  simp only [diagonalLogRatio, Real.exp_sum]
  exact pi_product_density _ _
    (fun i x ↦ exp (varianceLogRatio 1 (v i) (u i) (x ^ 2)))
    (fun i ↦ by unfold varianceLogRatio; fun_prop) (fun _ _ ↦ (exp_pos _).le)
    (fun i ↦ zeroNormal_change_variance (hv i) (hu i))

theorem diagonalNormal_second (hu : ∀ i, 0 ≤ u i) (i : I) :
    (∫ x, x i ^ 2 ∂diagonalNormal u) = u i := by
  classical
  have h := gaussianVector_diagonal hu
  have hm := (h.joint.eval i).memLp_two
  have he := variance_eq_sub hm
  rw [h.variance, Matrix.diagonal_apply_eq, h.mean, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  exact he.symm

theorem diagonalNormal_terms_integrable (v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (i : I) :
    Integrable (fun x ↦ varianceLogRatio 1 (v i) (u i) (x i ^ 2)) (diagonalNormal u) := by
  classical
  have hg := (gaussianVector_diagonal hu).joint.eval i
  exact ((integrable_const _).add (hg.memLp_two.integrable_sq.const_mul _)).div_const _

theorem diagonalLogRatio_integrable (v : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Integrable (diagonalLogRatio v u) (diagonalNormal u) :=
  integrable_finsetSum _ fun i _ ↦ diagonalNormal_terms_integrable v hu i

/-- Divergence relative to the standard normal product. -/
theorem diagonalLogRatio_mean (hu : ∀ i, 0 < u i) :
    (∫ x, diagonalLogRatio 1 u x ∂diagonalNormal u) =
      (∑ i, (u i - 1 - log (u i))) / 2 := by
  classical
  have hp (i : I) := (hu i).le
  unfold diagonalLogRatio
  rw [integral_finsetSum _ (fun i _ ↦ diagonalNormal_terms_integrable 1 hp i), sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  have hv := (gaussianVector_diagonal hp).joint.eval i
  have hi : Integrable (fun x ↦ x i ^ 2) (diagonalNormal u) := hv.memLp_two.integrable_sq
  simp only [varianceLogRatio, Pi.one_apply, Nat.cast_one, log_one, one_mul, inv_one]
  rw [integral_div, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, diagonalNormal_second hp]
  have := hu i
  field_simp
  ring

end ELU
