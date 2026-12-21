/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.GaussianProductMGF
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Complex Gaussian integral for a squared standard normal
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- Squaring removes any choice of a branch of the complex square root. -/
theorem gaussian_square_characteristic (t : ℝ) :
    (∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ) ^ 2) ∂gaussianReal 0 1) ^ 2 *
      (1 - 2 * Complex.I * t) = 1 := by
  let b := (1 : ℂ) / 2 - Complex.I * t
  have hb : 0 < b.re := by simp [b]
  have hb' : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  have he (x : ℝ) :
      gaussianPDFReal 0 1 x • Complex.exp (Complex.I * (t : ℂ) * (x : ℂ) ^ 2) =
        (↑(√(2 * π))⁻¹ : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc, ← Complex.exp_add]
    unfold b
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, mul_pow, integral_gaussian_sq_complex hb, ← Complex.ofReal_pow,
    inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, show 1 - 2 * Complex.I * (t : ℂ) = 2 * b by unfold b; ring]
  field_simp

end ELU
