/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Least squares from the normal equations

The loss is the finite-sample sum of squared errors for an intercept,
treatment, and exposure. A candidate satisfying the three normal equations is
a global minimizer. Another coefficient triple has the same loss exactly when
it produces the same fitted values at every observation.

These statements require no rank or nonempty-sample assumptions. They do not
by themselves establish coefficient uniqueness or construct a minimizer.
-/

@[expose] public section

open scoped BigOperators

namespace ELU

variable {n : ℕ}

/-- Sum of squared errors for outcome `y`, treatment `w`, exposure `d`, and
coefficients intercept `a`, treatment `t`, and exposure `h`, in that order. -/
noncomputable def regressionLoss (y w d : Fin n → ℝ) (a t h : ℝ) : ℝ :=
  ∑ i, (y i - a - t * w i - h * d i) ^ 2

/-- Relative to a candidate satisfying the normal equations, any change in
coefficients increases the loss by the squared change in fitted values. -/
theorem regressionLoss_eq_of_normal (y w d : Fin n → ℝ) (a0 t0 h0 : ℝ)
    (hs : ∑ i, (y i - a0 - t0 * w i - h0 * d i) = 0)
    (hw : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * w i = 0)
    (hd : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * d i = 0)
    (a t h : ℝ) :
    regressionLoss y w d a t h = regressionLoss y w d a0 t0 h0 +
      ∑ i, ((a - a0) + (t - t0) * w i + (h - h0) * d i) ^ 2 := by
  let e := fun i ↦ y i - a0 - t0 * w i - h0 * d i
  let z := fun i ↦ (a - a0) + (t - t0) * w i + (h - h0) * d i
  have hcross : ∑ i, e i * z i = 0 := by
    calc
      ∑ i, e i * z i = ∑ i,
          ((a - a0) * e i + (t - t0) * (e i * w i) + (h - h0) * (e i * d i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e, hs, hw, hd,
          mul_zero, add_zero]
  calc
    regressionLoss y w d a t h = ∑ i, (e i ^ 2 + z i ^ 2 - 2 * (e i * z i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [e, z]
      ring
    _ = regressionLoss y w d a0 t0 h0 + ∑ i, z i ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hcross, mul_zero, sub_zero]
      rfl

/-- A candidate satisfying the normal equations globally minimizes the squared-error loss. -/
theorem regressionLoss_min_of_normal (y w d : Fin n → ℝ) (a0 t0 h0 : ℝ)
    (hs : ∑ i, (y i - a0 - t0 * w i - h0 * d i) = 0)
    (hw : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * w i = 0)
    (hd : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * d i = 0)
    (a t h : ℝ) :
    regressionLoss y w d a0 t0 h0 ≤ regressionLoss y w d a t h := by
  rw [regressionLoss_eq_of_normal y w d a0 t0 h0 hs hw hd a t h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At a candidate satisfying the normal equations, equality of losses is
equivalent to equality of fitted values at every observation. -/
theorem regressionLoss_eq_iff_of_normal (y w d : Fin n → ℝ) (a0 t0 h0 : ℝ)
    (hs : ∑ i, (y i - a0 - t0 * w i - h0 * d i) = 0)
    (hw : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * w i = 0)
    (hd : ∑ i, (y i - a0 - t0 * w i - h0 * d i) * d i = 0)
    (a t h : ℝ) :
    regressionLoss y w d a t h = regressionLoss y w d a0 t0 h0 ↔
      ∀ i, (a - a0) + (t - t0) * w i + (h - h0) * d i = 0 := by
  rw [regressionLoss_eq_of_normal y w d a0 t0 h0 hs hw hd a t h, add_eq_left]
  simpa using Finset.sum_sq_eq_zero_iff Finset.univ
    (fun i ↦ (a - a0) + (t - t0) * w i + (h - h0) * d i)

end ELU
