/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.VarianceComponents
import Mathlib.Tactic.Ring

/-!
# Bounds with squared weights

The weight and the perturbation may be dependent.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X R Y : Ω → ℝ} {A B a b r : ℝ} {q : ℕ}

theorem lpNorm_square_two (hx : AllMoments μ X) :
    lpNorm (fun ω ↦ X ω ^ 2) 2 μ = lpNorm X 4 μ ^ 2 := by
  have he := lpNorm_even_pow hx.integrable.aestronglyMeasurable (by decide : 0 < 2)
  norm_num at he
  rw [lpNorm_two_eq_sqrt_integral (hx.pow 2).integrable.aestronglyMeasurable]
  simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, ← he]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrt_sq (sq_nonneg _)]

/-- Cauchy–Schwarz with a squared weight. -/
theorem squared_weight_power_le (hx : AllMoments μ X) (hr : AllMoments μ R)
    (h0 : ∀ ω, 0 ≤ R ω) (hq : 0 < q) (ha : lpNorm X 4 μ ≤ A)
    (hb : lpNorm R (2 * q) μ ≤ B) :
    (∫ ω, X ω ^ 2 * R ω ^ q ∂μ) ≤ A ^ 2 * B ^ q := by
  have ht := weighted_power_le (hx.pow 2 2 (by simp)) hr hq
  simp only [abs_of_nonneg (sq_nonneg (X _)), abs_of_nonneg (h0 _), lpNorm_square_two hx] at ht
  exact ht.trans (mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg ha _)
    (pow_le_pow_left₀ lpNorm_nonneg hb _) (pow_nonneg lpNorm_nonneg _) (sq_nonneg _))

/-- Pass from the even weighted moment to a second moment norm. -/
theorem lpNorm_weighted_power_le (hx : AllMoments μ X) (hr : AllMoments μ R)
    (h0 : ∀ ω, 0 ≤ R ω) (hq : 0 < q) (ha : lpNorm X 4 μ ≤ A)
    (hb : lpNorm R (2 * (↑(2 * q : ℕ))) μ ≤ B) :
    lpNorm (fun ω ↦ X ω * R ω ^ q) 2 μ ≤ A * B ^ q := by
  have ht := squared_weight_power_le hx hr h0 (by omega : 0 < 2 * q) ha hb
  rw [lpNorm_two_eq_sqrt_integral (hx.mul (hr.pow q)).integrable.aestronglyMeasurable]
  apply (sqrt_le_left (mul_nonneg (lpNorm_nonneg.trans ha)
    (pow_nonneg (lpNorm_nonneg.trans hb) _))).mpr
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm q 2] using ht

/-- An affine bound in a power of the perturbation, after weighting.
The two input norms can be bounded separately. -/
theorem lpNorm_weighted_affine (hx : AllMoments μ X) (hr : AllMoments μ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : ∀ ω, 0 ≤ R ω)
    (hy : ∀ ω, |Y ω| ≤ a + b * R ω ^ q)
    (h1 : lpNorm X 2 μ ≤ A) (h2 : lpNorm (fun ω ↦ X ω * R ω ^ q) 2 μ ≤ B) :
    lpNorm (fun ω ↦ X ω * Y ω) 2 μ ≤ a * A + b * B := by
  have hf := hx.abs.const_mul a
  have hg := (hx.mul (hr.pow q)).abs.const_mul b
  refine (lpNorm_mono_real ((hf.add hg) 2 (by simp)) ?_).trans ?_
  · intro ω
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (h0 ω) q)]
    exact (mul_le_mul_of_nonneg_left (hy ω) (abs_nonneg _)).trans_eq (by ring)
  · refine (lpNorm_add_le (hf 2 (by simp)) (g := fun ω ↦ b * |X ω * R ω ^ q|) one_le_two).trans ?_
    change lpNorm (a • fun ω ↦ |X ω|) 2 μ + lpNorm (b • fun ω ↦ |X ω * R ω ^ q|) 2 μ ≤ _
    simp only [lpNorm_const_smul, coe_nnNorm, norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      lpNorm_fun_abs hx.integrable.aestronglyMeasurable,
      lpNorm_fun_abs (hx.mul (hr.pow q)).integrable.aestronglyMeasurable]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end ELU
