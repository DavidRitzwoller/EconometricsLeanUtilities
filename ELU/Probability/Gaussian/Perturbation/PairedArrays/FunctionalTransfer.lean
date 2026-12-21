/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianFunctional
public import ELU.Algebra.TensorProducts.TensorDifference
import Mathlib.Tactic.Ring

/-!
# Finite changes of Gaussian covariances of square-integrable functions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace
namespace ELU

variable {I J Ω Ω' : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → I → ℝ} {Y : Ω → J → ℝ}
  {X' : Ω' → I → ℝ} {Y' : Ω' → J → ℝ} {S T : Matrix I J ℝ}
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {a b r p e : ℝ}

theorem SecondBound.transform_low (hf : SecondBound (whiteGaussian I) f a)
    (he : ∀ x, f (-x) = f x) (m : ℕ) (hm : m < 2) :
    gaussianTransform I hf.centered m = 0 := by
  change gaussianCoeff I m hf.centered = 0
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · rw [gaussianCoeff_zero, hf.centered_mean, zero_smul]
  exact gaussianCoeff_odd (hf.centered_even he) odd_one

variable [DecidableEq I] [DecidableEq J]

theorem StandardCoupling.functional_pairing (h : StandardCoupling μ X Y S)
    (hf : SecondBound (whiteGaussian I) f a) (hg : SecondBound (whiteGaussian J) g b) :
    cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ] =
      ⟪gaussianTransform I hf.centered,
        tensorTransfer S h.bound (gaussianTransform J hg.centered)⟫ := by
  rw [← h.pairing, covariance, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.centered_pullback h.fst, hg.centered_pullback h.snd] with ω h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem StandardCoupling.functional_change_right (h : StandardCoupling μ X Y S)
    (h' : StandardCoupling ν X' Y' T)
    (hf : SecondBound (whiteGaussian I) f a) (hg : SecondBound (whiteGaussian J) g b)
    (hg' : ∀ y, g (-y) = g y) (hr : 0 ≤ r) (hr' : r < 1)
    (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (hp : 0 ≤ p) (hs' : EuclideanBound S p) (ht' : EuclideanBound T p)
    (he : 0 ≤ e) (hd : EuclideanBound (S - T) e) :
    |cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ] - cov[fun z ↦ f (X' z), fun z ↦ g (Y' z); ν]| ≤
      2 / (1 - r) * p * e * a * b := by
  rw [h.functional_pairing hf hg, h'.functional_pairing hf hg, ← inner_sub_right]
  have hh := tensorTransfer_change h.bound h'.bound hr hr' hs ht hp hs' ht' he hd
    (hg.transform_low hg')
  rw [LinearIsometry.norm_map] at hh
  have hu : 0 ≤ 2 / (1 - r) * p * e := by have := sub_pos.mpr hr'; positivity
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map]
  exact (mul_le_mul hf.centered_norm
    (hh.trans (mul_le_mul_of_nonneg_left hg.centered_norm hu)) (norm_nonneg _) hf.nonneg).trans_eq
    (by ring)

theorem StandardCoupling.functional_change (h : StandardCoupling μ X Y S)
    (h' : StandardCoupling ν X' Y' T)
    (hf : SecondBound (whiteGaussian I) f a) (hg : SecondBound (whiteGaussian J) g b)
    (heven : (∀ x, f (-x) = f x) ∨ (∀ y, g (-y) = g y))
    (hr : 0 ≤ r) (hr' : r < 1) (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (hp : 0 ≤ p) (hs' : EuclideanBound S p) (ht' : EuclideanBound T p)
    (he : 0 ≤ e) (hd : EuclideanBound (S - T) e) :
    |cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ] - cov[fun z ↦ f (X' z), fun z ↦ g (Y' z); ν]| ≤
      2 / (1 - r) * p * e * a * b := by
  rcases heven with h1 | h2
  · rw [covariance_comm, covariance_comm (μ := ν), mul_right_comm _ a b]
    exact h.swap.functional_change_right h'.swap hg hf h1 hr hr' hs.transpose ht.transpose hp
      hs'.transpose ht'.transpose he (by rw [← transpose_sub]; exact hd.transpose)
  exact h.functional_change_right h' hf hg h2 hr hr' hs ht hp hs' ht' he hd

end ELU
