/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
public import ELU.Probability.Gaussian.Arrays.GaussianVector
import ELU.Probability.Gaussian.Moments.GaussianMoments
import Mathlib.Tactic.Linarith

/-!
# Second moment norm of two coordinates of a centered Gaussian
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}
  {X : Ω → I → ℝ} {A : Matrix I I ℝ} {K : ℝ}

/-- Cauchy–Schwarz and the Gaussian fourth moment with no requirement
that the two labels be distinct. -/
theorem GaussianVector.product_norm (h : GaussianVector μ X A)
    (hd : ∀ i, A i i ≤ K) (i j : I) :
    lpNorm (fun ω ↦ X ω i * X ω j) 2 μ ≤ √3 * K := by
  have h4 (k : I) : lpNorm (fun ω ↦ X ω k) 4 μ ≤ √(√3 * K) := by
    have hk : 0 ≤ A k k := (h.variance k) ▸ variance_nonneg _ _
    have hp := hk.trans (hd k)
    have hg := h.joint.eval k
    have he := gaussian_fourth hg (h.mean k)
    rw [h.variance] at he
    have ht : (∫ ω, X ω k ^ (2 * 2) ∂μ) ≤ (√(√3 * K)) ^ (2 * 2) := by
      rw [pow_mul, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      exact he.trans_le (by gcongr; exact hd k)
    have hb := lpNorm_even_le hg.aemeasurable.aestronglyMeasurable (by decide : 0 < 2)
      (sqrt_nonneg (√3 * K)) ht
    norm_num at hb
    simpa using hb
  have hg (k : I) := allMoments_gaussian (h.joint.eval k)
  have hm := lpNorm_mul_double (p := 2) (hg i _ (by norm_num)) (hg j _ (by norm_num))
  norm_num at hm
  refine hm.trans ((mul_le_mul (h4 i) (h4 j) lpNorm_nonneg (sqrt_nonneg _)).trans_eq ?_)
  have hk : 0 ≤ A i i := (h.variance i) ▸ variance_nonneg _ _
  exact Real.mul_self_sqrt (mul_nonneg (sqrt_nonneg _) (hk.trans (hd i)))

end ELU
