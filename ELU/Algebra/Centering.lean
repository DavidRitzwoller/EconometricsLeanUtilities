/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Finite-sample centering

This module implements the sample means and centered vectors in `eq: centered def`
of the manuscript snapshot dated 2026-12-17. A Lean index `i : Fin n` corresponds
to paper index `i.val + 1`.

The definitions are total: the empty-vector mean is zero. Empirical use assumes
`0 < n`, but the zero-sum and idempotence identities also hold for the empty vector.
The bridge to `Fintype.balance` reuses mathlib's finite-average algebra.
-/

@[expose] public section

open scoped BigOperators

namespace ELU

variable {n : ℕ}

/-- The arithmetic sample mean. It is zero when the index set is empty. -/
noncomputable def sampleMean (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / (n : ℝ)

/-- Subtract the arithmetic sample mean from each entry. -/
noncomputable def center (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - sampleMean x

/-- The paper-facing sample mean agrees with mathlib's finite average. -/
theorem sampleMean_eq_expect (x : Fin n → ℝ) :
    sampleMean x = 𝔼 i, x i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rfl

/-- The paper-facing centering operation agrees with mathlib's balancing operation. -/
theorem center_eq_balance (x : Fin n → ℝ) :
    center x = Fintype.balance x := by
  funext i
  simp only [center, Fintype.balance_apply, sampleMean_eq_expect]

/-- The entries of a centered vector sum to zero. No stochastic assumptions are needed. -/
theorem sum_center (x : Fin n → ℝ) :
    ∑ i, center x i = 0 := by
  rw [center_eq_balance]
  exact Fintype.sum_balance x

/-- The arithmetic mean of a centered vector is zero. -/
theorem sampleMean_center (x : Fin n → ℝ) :
    sampleMean (center x) = 0 := by
  simp only [sampleMean, sum_center, zero_div]

/-- Centering twice has the same effect as centering once. -/
theorem center_idempotent (x : Fin n → ℝ) :
    center (center x) = center x := by
  simp only [center_eq_balance, Fintype.balance_idem]

/-- Sample means preserve addition. -/
theorem sampleMean_add (x y : Fin n → ℝ) :
    sampleMean (fun i ↦ x i + y i) = sampleMean x + sampleMean y := by
  simp only [sampleMean_eq_expect, Finset.expect_add_distrib]

/-- A constant vector has that constant as its mean when the sample is nonempty. -/
theorem sampleMean_const (hn : 0 < n) (c : ℝ) :
    sampleMean (fun _ : Fin n ↦ c) = c := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sampleMean_eq_expect]
  exact Fintype.expect_const c

/-- Adding a common constant leaves centered observations unchanged. -/
theorem center_add_const (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    center (fun i ↦ x i + c) = center x := by
  funext i
  simp only [center, sampleMean_add, sampleMean_const hn]
  exact add_sub_add_right_eq_sub (x i) (sampleMean x) c

end ELU
