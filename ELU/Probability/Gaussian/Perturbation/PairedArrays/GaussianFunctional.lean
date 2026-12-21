/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.SecondBound
public import ELU.Literature.Veraar.Theorem

/-!
# Covariance contraction for measurable functions under a Gaussian coupling
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace ELU

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {a b r : ℝ}

/-- Center a square integrable function under standard Gaussian measure. -/
noncomputable def SecondBound.centered (hf : SecondBound (whiteGaussian I) f a) : WhiteL2 I :=
  (hf.mem.sub (memLp_const ((whiteGaussian I)[f]))).toLp _

theorem SecondBound.centered_ae (hf : SecondBound (whiteGaussian I) f a) :
    hf.centered =ᵐ[whiteGaussian I] fun x ↦ f x - (whiteGaussian I)[f] :=
  MemLp.coeFn_toLp _

theorem SecondBound.centered_mean (hf : SecondBound (whiteGaussian I) f a) :
    ⟪wickVector (0 : I → ℝ), hf.centered⟫ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, f x - (whiteGaussian I)[f] ∂whiteGaussian I := by
      apply integral_congr_ae
      filter_upwards [wickVector_ae 0, hf.centered_ae] with x hx hy
      simp [RCLike.inner_apply, hx, hy, wickExp]
    _ = 0 := by
      rw [integral_sub (hf.mem.integrable one_le_two) (integrable_const _), integral_const]
      simp

theorem SecondBound.centered_even (hf : SecondBound (whiteGaussian I) f a)
    (he : ∀ x, f (-x) = f x) : whiteReflection I hf.centered = hf.centered := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (whiteGaussian_neg I)).trans ?_
  filter_upwards [(whiteGaussian_neg I).quasiMeasurePreserving.ae hf.centered_ae,
    hf.centered_ae] with x h1 h2
  simp only [Function.comp_apply] at *
  rw [h1, h2, he]

theorem SecondBound.centered_norm (hf : SecondBound (whiteGaussian I) f a) :
    ‖hf.centered‖ ≤ a := by
  refine le_trans ?_ hf.bound
  rw [SecondBound.centered, Lp.norm_toLp, ← lpNorm, lpNorm_two_eq_sqrt_integral
    (hf.mem.sub (memLp_const _)).aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral hf.mem.aestronglyMeasurable]
  apply sqrt_le_sqrt
  have ht := variance_le_expectation_sq hf.mem.aestronglyMeasurable
  rw [variance_eq_integral hf.mem.aemeasurable] at ht
  exact ht

theorem SecondBound.centered_pullback (hf : SecondBound (whiteGaussian I) f a)
    (hx : MeasurePreserving X μ (whiteGaussian I)) :
    gaussianPullback hx hf.centered =ᵐ[μ] fun ω ↦ f (X ω) - μ[fun z ↦ f (X z)] := by
  refine (gaussianPullback_ae hx hf.centered_ae).trans ?_
  have he : (whiteGaussian I)[f] = μ[fun z ↦ f (X z)] := by
    rw [← hx.map_eq, integral_map hx.aemeasurable hf.measurable.aestronglyMeasurable]
  exact Filter.Eventually.of_forall fun x ↦ congrArg (f (X x) - ·) he

theorem StandardCoupling.functional_bound [DecidableEq I] [DecidableEq J]
    (h : StandardCoupling μ X Y S) (hf : SecondBound (whiteGaussian I) f a)
    (hg : SecondBound (whiteGaussian J) g b)
    (he : (∀ x, f (-x) = f x) ∨ (∀ y, g (-y) = g y)) (hr : 0 ≤ r)
    (hb : EuclideanBound S r) :
    |cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ]| ≤ r ^ 2 * a * b := by
  have ht : cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ] =
      ⟪gaussianPullback h.fst hf.centered, gaussianPullback h.snd hg.centered⟫ := by
    rw [covariance, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.centered_pullback h.fst, hg.centered_pullback h.snd] with ω h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [ht]
  refine (even_gaussian_contraction Ω I J h _ _ hf.centered_mean hg.centered_mean
    (he.imp hf.centered_even hg.centered_even) r hr hb).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf.centered_norm (sq_nonneg _))
    hg.centered_norm (norm_nonneg _) (mul_nonneg (sq_nonneg _) hf.nonneg)

end ELU
