/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FWL

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact coefficient-error and score identities

For arbitrary reference coefficients, the error in the FWL exposure coefficient
equals a residualized-exposure score divided by its sum of squares. The same
identity holds for the exposure coordinate of any least-squares minimizer.

This is the deterministic algebra underlying `eq: score exact estimator ratio`
in the frozen manuscript. The reference residual is defined by subtraction;
no mean-zero, exogeneity, or population-optimality premise is imposed. Identifying
the paper's population residual requires its common-mean/model bridge separately.

The normalized forms multiply numerator and denominator by `((n : ℝ) ^ 2)⁻¹`,
the paper's `n⁻²`. Nonzero sample size follows from positive treatment variation.
-/

@[expose] public section

open scoped BigOperators

namespace ELU

variable {n : ℕ}

/-- Residual relative to arbitrary reference coefficients. Data arguments are
outcome, treatment, exposure; coefficients are intercept, treatment, exposure. -/
noncomputable def referenceResidual (y w d : Fin n → ℝ) (a0 t0 h0 : ℝ) (i : Fin n) : ℝ :=
  y i - a0 - t0 * w i - h0 * d i

/-- Orthogonality removes the reference intercept and treatment terms from the
score. This numerator identity needs no positive residual exposure variation. -/
theorem sum_residualize_mul_referenceResidual (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) (a0 t0 h0 : ℝ) :
    ∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i =
      (∑ i, residualize d w i * y i) - h0 * (∑ i, (residualize d w i) ^ 2) := by
  calc
    ∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i =
        ∑ i, (residualize d w i * y i - a0 * residualize d w i -
          t0 * (residualize d w i * w i) - h0 * (residualize d w i * d i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [referenceResidual]
      ring
    _ = (∑ i, residualize d w i * y i) - h0 * (∑ i, (residualize d w i) ^ 2) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_residualize,
        sum_residualize_mul_treatment d w hw, sum_residualize_mul_exposure d w hw,
        mul_zero, sub_zero]

/-- The FWL exposure coefficient's difference from an arbitrary reference value
is exactly the reference-residual score divided by residual exposure variation. -/
theorem fwlExposure_sub_eq_score (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a0 t0 h0 : ℝ) :
    fwlExposure y w d - h0 =
      (∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i) /
        (∑ i, (residualize d w i) ^ 2) := by
  rw [sum_residualize_mul_referenceResidual y w d hw a0 t0 h0, sub_div,
    mul_div_cancel_right₀ _ (ne_of_gt hd)]
  rfl

/-- The score identity holds for the exposure coordinate of any global OLS
minimizer, using the proved minimizer characterization from A3. -/
theorem olsExposure_sub_eq_score (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a t h : ℝ)
    (hmin : ∀ a' t' h', regressionLoss y w d a t h ≤ regressionLoss y w d a' t' h')
    (a0 t0 h0 : ℝ) :
    h - h0 = (∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i) /
      (∑ i, (residualize d w i) ^ 2) := by
  have hh := ((fwl_minimizer_iff y w d hw hd a t h).mp hmin).2.2
  rw [hh]
  exact fwlExposure_sub_eq_score y w d hw hd a0 t0 h0

/-- The exact FWL score identity with the manuscript's common `n⁻²`
normalization. Positive treatment variation ensures this factor is nonzero. -/
theorem fwlExposure_sub_eq_normalized_score (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a0 t0 h0 : ℝ) :
    fwlExposure y w d - h0 =
      (((n : ℝ) ^ 2)⁻¹ * ∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i) /
        (((n : ℝ) ^ 2)⁻¹ * ∑ i, (residualize d w i) ^ 2) := by
  have hn : n ≠ 0 := by
    intro hn
    subst n
    simp at hw
  have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hnReal))]
  exact fwlExposure_sub_eq_score y w d hw hd a0 t0 h0

/-- The normalized score identity for any global OLS minimizer. -/
theorem olsExposure_sub_eq_normalized_score (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a t h : ℝ)
    (hmin : ∀ a' t' h', regressionLoss y w d a t h ≤ regressionLoss y w d a' t' h')
    (a0 t0 h0 : ℝ) :
    h - h0 =
      (((n : ℝ) ^ 2)⁻¹ * ∑ i, residualize d w i * referenceResidual y w d a0 t0 h0 i) /
        (((n : ℝ) ^ 2)⁻¹ * ∑ i, (residualize d w i) ^ 2) := by
  have hh := ((fwl_minimizer_iff y w d hw hd a t h).mp hmin).2.2
  rw [hh]
  exact fwlExposure_sub_eq_normalized_score y w d hw hd a0 t0 h0

end ELU
