/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Centering

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite-sample residualization

`residualize d w` implements the residualized exposure in `eq: score exposure def`
of the manuscript snapshot dated 2026-12-17. The exposure argument comes first,
followed by treatment. Both are arbitrary finite real vectors.

The definition is total: when the centered treatment sum of squares is zero,
the quotient is zero and the residual is just the centered exposure. The
orthogonality and squared-sum theorems below are stated on samples with positive
centered treatment sum of squares. The zero-sum theorem needs no such premise.

These are deterministic algebraic identities. They do not yet establish the
least-squares minimization property or uniqueness of regression coefficients.
-/

@[expose] public section

open scoped BigOperators

namespace ELU

variable {n : ℕ}

/-- Center exposure `d`, then remove its component along centered treatment `w`.
Real division is total, so a zero denominator gives `center d`. -/
noncomputable def residualize (d w : Fin n → ℝ) (i : Fin n) : ℝ :=
  center d i -
    ((∑ k, center d k * center w k) / (∑ k, (center w k) ^ 2)) * center w i

/-- Residualized exposure sums to zero, even for empty or constant-treatment samples. -/
theorem sum_residualize (d w : Fin n → ℝ) :
    ∑ i, residualize d w i = 0 := by
  simp only [residualize, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_center,
    mul_zero, sub_self]

/-- With positive centered treatment sum of squares, the residual is orthogonal
to centered treatment. -/
theorem sum_residualize_mul_center (d w : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, residualize d w i * center w i = 0 := by
  simp only [residualize, sub_mul, mul_assoc, ← pow_two, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [div_mul_cancel₀ _ (ne_of_gt hw), sub_self]

/-- Zero-sum residuals orthogonal to centered treatment are also orthogonal to
the original treatment vector. -/
theorem sum_residualize_mul_treatment (d w : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, residualize d w i * w i = 0 := by
  calc
    ∑ i, residualize d w i * w i =
        ∑ i, (residualize d w i * center w i +
          residualize d w i * sampleMean w) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [center]
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, sum_residualize_mul_center d w hw,
        ← Finset.sum_mul, sum_residualize, zero_mul, add_zero]

/-- The residual's cross-product with exposure equals its own sum of squares.
This is an algebraic input to the later FWL coefficient theorem. -/
theorem sum_residualize_mul_exposure (d w : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, residualize d w i * d i = ∑ i, (residualize d w i) ^ 2 := by
  let b := (∑ k, center d k * center w k) / (∑ k, (center w k) ^ 2)
  calc
    ∑ i, residualize d w i * d i =
        ∑ i, ((residualize d w i) ^ 2 +
          b * (residualize d w i * center w i) +
          residualize d w i * sampleMean d) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [residualize, center, b]
      ring
    _ = ∑ i, (residualize d w i) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_residualize_mul_center d w hw, mul_zero, add_zero,
        ← Finset.sum_mul, sum_residualize, zero_mul, add_zero]

/-- Removing the centered treatment component subtracts its explained sum of
squares from the centered exposure sum of squares. -/
theorem sum_sq_residualize (d w : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, (residualize d w i) ^ 2 =
      (∑ i, (center d i) ^ 2) -
        (∑ i, center d i * center w i) ^ 2 / (∑ i, (center w i) ^ 2) := by
  let b := (∑ k, center d k * center w k) / (∑ k, (center w k) ^ 2)
  have hcenter : ∑ i, residualize d w i * center d i =
      ∑ i, (residualize d w i) ^ 2 := by
    simp only [center, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_residualize, zero_mul, sub_zero, sum_residualize_mul_exposure d w hw]
  calc
    ∑ i, (residualize d w i) ^ 2 = ∑ i, residualize d w i * center d i :=
      hcenter.symm
    _ = ∑ i, ((center d i) ^ 2 - b * (center d i * center w i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [residualize, b]
      ring
    _ = (∑ i, (center d i) ^ 2) -
        (∑ i, center d i * center w i) ^ 2 / (∑ i, (center w i) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [b]
      ring

end ELU
