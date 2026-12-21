/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.GaussianProductNorm
public import ELU.Probability.Gaussian.Moments.GaussianMoments
import Mathlib.Tactic.Ring

/-!
# Fourth moment norm of Gaussian coordinate products
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℝ}

theorem gaussian_eighth {Z : Ω → ℝ} (h : HasGaussianLaw Z μ) (hm : μ[Z] = 0) :
    (∫ ω, Z ω ^ 8 ∂μ) = 105 * Var[Z; μ] ^ 4 := by
  rw [gaussian_moment_succ_succ h hm 6, gaussian_sixth h hm]
  norm_num
  ring

/-- Each standard deviation is bounded by K. Hölder and Wick then
give a fourth moment bound for any pair, including a repeated coordinate. -/
theorem GaussianVector.product_fourth_norm [Finite I] {X : Ω → I → ℝ}
    {A : Matrix I I ℝ} (h : GaussianVector μ X A)
    (hk : 0 ≤ K) (hd : ∀ i, A i i ≤ K ^ 2) (i j : I) :
    lpNorm (fun ω ↦ X ω i * X ω j) 4 μ ≤ 4 * K ^ 2 := by
  have h8 (k : I) : lpNorm (fun ω ↦ X ω k) 8 μ ≤ 2 * K := by
    have hg := h.joint.eval k
    have hv : 0 ≤ A k k := (h.variance k) ▸ variance_nonneg _ _
    have ht : (∫ ω, X ω k ^ (2 * 4) ∂μ) ≤ (2 * K) ^ (2 * 4) := by
      rw [show (2 * 4 : ℕ) = 8 by decide, gaussian_eighth hg (h.mean k), h.variance]
      calc
        _ ≤ 105 * (K ^ 2) ^ 4 := by gcongr; exact hd k
        _ ≤ _ := by nlinarith [show 0 ≤ K ^ 8 by positivity]
    have hb := lpNorm_even_le hg.aemeasurable.aestronglyMeasurable (by decide : 0 < 4)
      (by positivity : 0 ≤ 2 * K) ht
    norm_num at hb
    exact hb
  have hg (k : I) := allMoments_gaussian (h.joint.eval k)
  have hm := lpNorm_mul_double (p := 4) (hg i _ (by norm_num)) (hg j _ (by norm_num))
  norm_num at hm
  exact hm.trans ((mul_le_mul (h8 i) (h8 j) lpNorm_nonneg
    (by positivity : 0 ≤ 2 * K)).trans_eq (by ring))

end ELU
