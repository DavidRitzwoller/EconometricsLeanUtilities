/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating a continuous choice of an inverse square root

The relation need only hold on the set where a derivative is wanted.
In particular it suffices to know continuity along a closed segment.
-/

@[expose] public section
open Filter Set Finset
open scoped Topology
namespace ELU

variable {s : Set ℝ} {x : ℝ} {f g : ℝ → ℂ} {z : ℂ}

theorem hasDerivWithinAt_of_sq (hf : ContinuousWithinAt f s x) (hx : f x ≠ 0)
    (hg : HasDerivWithinAt (fun t ↦ f t ^ 2) z s x) :
    HasDerivWithinAt f (z / (f x + f x)) s x := by
  have ht : Tendsto (fun t ↦ f t + f x) (𝓝[s \ {x}] x) (𝓝 (f x + f x)) :=
    ((hf.mono (sdiff_subset (t := {x}))).add continuousWithinAt_const)
  have hn : f x + f x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hx
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg ⊢
  refine (hg.div ht hn).congr' ?_
  filter_upwards [ht.eventually_ne hn] with t h
  change slope (fun t ↦ f t ^ 2) x t / (f t + f x) = slope f x t
  rw [div_eq_iff h, slope_def_module, slope_def_module, Complex.real_smul,
    Complex.real_smul]
  ring

theorem hasDerivWithinAt_inv_sq (hf : ContinuousWithinAt f s x) (hx : x ∈ s)
    (he : ∀ y ∈ s, f y ^ 2 * g y = 1)
    (hg : HasDerivWithinAt g (z * g x) s x) :
    HasDerivWithinAt f (-z / 2 * f x) s x := by
  have hn := (mul_ne_zero_iff.mp ((he x hx).trans_ne one_ne_zero))
  have h := (hg.inv hn.2).congr (f₁ := fun y ↦ f y ^ 2)
    (fun y hy ↦ eq_inv_of_mul_eq_one_left (he y hy)) (eq_inv_of_mul_eq_one_left (he x hx))
  have hp := (pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hn.1
  convert hasDerivWithinAt_of_sq hf hp h using 1
  rw [← two_mul (f x)]
  have ht := he x hx
  have := hn.2
  field_simp
  linear_combination -z * ht

/-- Multiplicative derivatives are additive across independent factors. -/
theorem hasDerivWithinAt_log_product {J : Type*} (u : Finset J)
    {F : J → ℝ → ℂ} {Z : J → ℂ} (h : ∀ j, HasDerivWithinAt (F j) (Z j * F j x) s x) :
    HasDerivWithinAt (fun t ↦ ∏ j ∈ u, F j t) ((∑ j ∈ u, Z j) * ∏ j ∈ u, F j x) s x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hasDerivWithinAt_const (x := x) (s := s) (1 : ℂ))
  | @insert j u hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    convert (h j).mul ih using 1
    ring

end ELU
