/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.SquaredWeight
public import ELU.Analysis.Series.WeightedExponentialFourth
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A local exponential bound in second moment norm

Outside the local interval the change is at most affine. The eighth
and tenth weighted moments control its two exterior terms.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X R Y F : Ω → ℝ} {A B a b c v t K : ℝ}

theorem weighted_exponential_norm (hx : AllMoments μ X) (hr : AllMoments μ R)
    (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 16 * exp 1 * K * (2 * t) ≤ 1 / 2) (v : ℝ)
    (hm : ∀ n : ℕ, (∫ ω, X ω ^ 2 * R ω ^ n ∂μ) ≤ B * (K * n) ^ n) :
    MemLp (fun ω ↦ X ω * ((v ^ 2 + R ω ^ 2) * exp (t * R ω))) 2 μ ∧
    lpNorm (fun ω ↦ X ω * ((v ^ 2 + R ω ^ 2) * exp (t * R ω))) 2 μ ≤
      √(4 * (v ^ 4 * B + 256 * exp 4 * B * K ^ 4)) := by
  obtain ⟨hi,hu⟩ := weighted_exponential_square (hx.pow 2) hr (fun _ ↦ sq_nonneg _)
    hp hB hK (by positivity) hs v hm
  have hh (ω : Ω) : (X ω * ((v ^ 2 + R ω ^ 2) * exp (t * R ω))) ^ 2 =
      X ω ^ 2 * (v ^ 2 + R ω ^ 2) ^ 2 * exp (2 * t * R ω) := by
    rw [mul_pow, mul_pow, sq (exp _), ← exp_add, mul_assoc 2, two_mul, mul_assoc]
  have hf : AEStronglyMeasurable
      (fun ω ↦ X ω * ((v ^ 2 + R ω ^ 2) * exp (t * R ω))) μ :=
    (hx.integrable.aemeasurable.mul
      ((((allMoments_const (v ^ 2)).add (hr.pow 2)).integrable.aemeasurable).mul
        (hr.const_mul t).integrable.aemeasurable.exp)).aestronglyMeasurable
  rw [lpNorm_two_eq_sqrt_integral hf, memLp_two_iff_integrable_sq hf]
  simp_rw [hh]
  exact ⟨hi, sqrt_le_sqrt hu⟩

theorem lpNorm_const_mul_real (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (hc : 0 ≤ c) :
    lpNorm (fun ω ↦ c * X ω) 2 μ = c * lpNorm X 2 μ := by
  change lpNorm (c • X) 2 μ = _
  rw [lpNorm_const_smul, coe_nnNorm, norm_eq_abs, abs_of_nonneg hc]

/-- Minkowski after multiplying the exterior envelope by the fourth
power of the ratio to the local cutoff. -/
theorem lpNorm_weighted_local (hx : AllMoments μ X) (hr : AllMoments μ R)
    (hf : MemLp (fun ω ↦ X ω * F ω) 2 μ) (hF : ∀ ω, 0 ≤ F ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hA : 0 ≤ A) (hp : ∀ ω, 0 ≤ R ω)
    (hl : ∀ ω, R ω ≤ c → |Y ω| ≤ A * F ω)
    (hg : ∀ ω, c < R ω → |Y ω| ≤ a + b * R ω) :
    lpNorm (fun ω ↦ X ω * Y ω) 2 μ ≤ A * lpNorm (fun ω ↦ X ω * F ω) 2 μ +
      (a / c ^ 4 * lpNorm (fun ω ↦ X ω * R ω ^ 4) 2 μ +
      b / c ^ 4 * lpNorm (fun ω ↦ X ω * R ω ^ 5) 2 μ) := by
  have hi := hf.norm.const_mul A
  have hj := (hx.mul (hr.pow 4)).abs.const_mul (a / c ^ 4)
  have hk := (hx.mul (hr.pow 5)).abs.const_mul (b / c ^ 4)
  have hm := hi.add ((hj.add hk) 2 (by simp))
  refine (lpNorm_mono_real hm ?_).trans ?_
  · intro ω
    have hr0 := hp ω
    have hf0 := hF ω
    have ht : |Y ω| ≤ A * F ω + (a / c ^ 4 * R ω ^ 4 + b / c ^ 4 * R ω ^ 5) := by
      rcases le_or_gt (R ω) c with h | h
      · exact (hl ω h).trans (le_add_of_nonneg_right (by positivity))
      refine (hg ω h).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      calc
        _ = (a + b * R ω) / c ^ 4 * c ^ 4 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ (a + b * R ω) / c ^ 4 * R ω ^ 4 := by gcongr
        _ = _ := by ring
    simp only [Pi.add_apply, norm_eq_abs, abs_mul, abs_of_nonneg hf0, abs_pow,
      abs_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring)
  · refine (lpNorm_add_le hi one_le_two).trans
      ((add_le_add le_rfl (lpNorm_add_le (hj 2 (by simp)) one_le_two)).trans_eq ?_)
    rw [lpNorm_const_mul_real _ _ _ hA, lpNorm_const_mul_real _ _ _ (by positivity),
      lpNorm_const_mul_real _ _ _ (by positivity)]
    simp only [norm_eq_abs, lpNorm_fun_abs hf.aestronglyMeasurable,
      lpNorm_fun_abs (hx.mul (hr.pow 4)).integrable.aestronglyMeasurable,
      lpNorm_fun_abs (hx.mul (hr.pow 5)).integrable.aestronglyMeasurable]

end ELU
