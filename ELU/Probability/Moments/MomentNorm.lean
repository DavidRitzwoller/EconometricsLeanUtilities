/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.AllMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral powers and real moment norms

Integer orders, the product estimate at twice the order and a
weighted absolute moment estimate under a finite measure.
-/

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
  {q : ℕ} {p : ℝ≥0∞}

theorem AllMoments.abs (h : AllMoments μ X) : AllMoments μ (fun ω ↦ |X ω|) :=
  fun _ hp ↦ (h _ hp).norm

theorem AllMoments.of_abs_le (h : AllMoments μ Y) (hx : AEStronglyMeasurable X μ)
    (he : ∀ᵐ ω ∂μ, |X ω| ≤ Y ω) : AllMoments μ X :=
  fun _ hp ↦ (h _ hp).mono' hx he

/-- Positive integer moment as a power of the real moment norm. -/
theorem lpNorm_nat_pow (hx : AEStronglyMeasurable X μ) (hq : 0 < q) :
    lpNorm X q μ ^ q = ∫ ω, |X ω| ^ q ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ ↦ by positivity) hq.ne'

theorem lpNorm_even_pow (hx : AEStronglyMeasurable X μ) (hq : 0 < q) :
    lpNorm X (2 * q) μ ^ (2 * q) = ∫ ω, X ω ^ (2 * q) ∂μ := by
  have h := lpNorm_nat_pow hx (show 0 < 2 * q by omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, pow_mul, sq_abs] using h

theorem lpNorm_even_le (hx : AEStronglyMeasurable X μ) (hq : 0 < q)
    {r : ℝ} (hr : 0 ≤ r) (h : (∫ ω, X ω ^ (2 * q) ∂μ) ≤ r ^ (2 * q)) :
    lpNorm X (2 * q) μ ≤ r := by
  exact le_of_pow_le_pow_left₀ (by omega : 2 * q ≠ 0) hr
    ((lpNorm_even_pow hx hq).trans_le h)

/-- Hölder with equal exponents, including arbitrary finite real orders. -/
theorem lpNorm_mul_double (hx : MemLp X (2 * p) μ) (hy : MemLp Y (2 * p) μ) :
    lpNorm (fun ω ↦ X ω * Y ω) p μ ≤ lpNorm X (2 * p) μ * lpNorm Y (2 * p) μ := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    constructor
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hx.eLpNorm_ne_top hy.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hx.aestronglyMeasurable hy.aestronglyMeasurable)

/-- Weighted absolute moment with a square integrable weight. -/
theorem weighted_power_le [IsFiniteMeasure μ] (hx : MemLp X 2 μ) (hy : AllMoments μ Y)
    (hq : 0 < q) :
    (∫ ω, |X ω| * |Y ω| ^ q ∂μ) ≤ lpNorm X 2 μ * lpNorm Y (2 * q) μ ^ q := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := X) (g := fun ω ↦ Y ω ^ q)
    HolderConjugate.two_two (by simpa using hx)
    (by simpa using hy.pow q 2 (by simp))
  have h2 := lpNorm_even_pow hx.aestronglyMeasurable (q := 1) one_pos
  norm_num at h2
  have he := lpNorm_even_pow hy.integrable.aestronglyMeasurable hq
  simp only [norm_eq_abs, rpow_two, sq_abs, ← pow_mul, ← sqrt_eq_rpow] at h
  rw [mul_comm q 2, ← he, ← h2, Real.sqrt_sq lpNorm_nonneg, Nat.mul_comm 2 q, pow_mul,
    Real.sqrt_sq (pow_nonneg lpNorm_nonneg _)] at h
  simpa only [pow_abs] using h

end ELU
