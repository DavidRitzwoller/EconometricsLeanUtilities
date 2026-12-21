/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.QuadraticContraction
public import ELU.Probability.Gaussian.QuadraticForms.DispersionShortfall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Empirical dispersion of a block of correlated Gaussian quadratic forms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped MatrixOrder
namespace ELU
variable {m : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : Ω → Fin m → I → ℝ} {A M : Matrix I I ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}

theorem quadraticVariance_nonneg (hm : M.PosSemidef) (ha : A.IsHermitian) :
    0 ≤ quadraticVariance A M := by
  classical
  let S := CFC.sqrt M
  have hs : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hr : Sᵀ = S := by simpa [IsHermitian] using hs.isHermitian
  have hz := (gaussianVector_pi I).mulVec S
  rw [Matrix.mul_one, hr, show S * S = M from CFC.sqrt_mul_sqrt_self M hm.nonneg] at hz
  exact (variance_nonneg _ _).trans_eq (hz.deviation_moments ha hm).2.2.2

/-- A mean-square bound for the block mean and a one-sided bound for
the expected deficit of the within-block sample variance. -/
theorem GaussianArray.quadratic_block (h : GaussianArray μ X M G)
    (hm : M.PosSemidef) (ha : A.IsHermitian) (hg : G.PosSemidef)
    (hd : ∀ j, G j j = 1) (hs : (∑ i, ∑ j, G i j ^ 2) ≤ (m : ℝ) * C)
    (hn : 0 < m) :
    let Q := fun ω i ↦ quadraticValue A (X ω i)
    (∫ ω, (sampleMean (Q ω) - (A * M).trace) ^ 2 ∂μ) ≤ C / m * quadraticVariance A M ∧
    (∫ ω, max 0 (quadraticVariance A M / 2 - sampleSpread (Q ω)) ∂μ) ≤
      17 * C / m * quadraticVariance A M := by
  have := h.joint.isProbabilityMeasure
  have hn' : 0 < (m : ℝ) := by exact_mod_cast hn
  have hv := quadraticVariance_nonneg hm ha
  have hx (j) := (h.column j (hd j)).quadratic_moments A 2 (by simp)
  have hw (j) := (h.column j (hd j)).deviation_moments ha hm
  have ht (j) := ((hw j).1.pow 2) 2 (by simp)
  intro Q
  rw [show 17 * C / m = C / m + 16 * C / m by ring]
  refine expected_sampleSpread_shortfall hn (X := Q) hx hv
    (fun j ↦ (h.column j (hd j)).quadratic_mean _ (fun i k ↦ hm.1.apply k i))
    (fun j ↦ (hw j).2.2.1) ht ?_ ?_
  · rw [variance_sampleMean (X := fun j ω ↦ Q ω j) hx]
    have he (i j : Fin m) : cov[fun ω ↦ Q ω i, fun ω ↦ Q ω j; μ] =
        G i j ^ 2 * quadraticVariance A M :=
      h.quadratic_covariance A A (fun p q ↦ ha.apply q p) (fun p q ↦ hm.1.apply q p) i j
    simp only [he, ← sum_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hv)
      (sq_nonneg _)).trans_eq ?_
    field_simp
  · have hb := variance_sampleMean (X := fun j ω ↦ quadraticDeviation A M (X ω j) ^ 2) ht
    refine hb.le.trans ?_
    have he := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
      (le_abs_self _).trans (h.quadratic_square_covariance ha hm hg i j (hd i) (hd j))
    simp only [← sum_mul] at he
    refine (div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right hs
      (by positivity))) (sq_nonneg _)).trans_eq ?_
    field_simp

end ELU
