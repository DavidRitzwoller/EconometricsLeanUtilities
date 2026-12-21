/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.Janson.Statement

/-!
# Gaussian chaos pairing by extension from exponential vectors
-/

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
namespace ELU

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}

theorem gaussianPullback_ae (h : MeasurePreserving X μ (whiteGaussian I))
    {f : WhiteL2 I} {u : (I → ℝ) → ℝ} (hf : f =ᵐ[whiteGaussian I] u) :
    gaussianPullback h f =ᵐ[μ] u ∘ X := by
  exact (Lp.coeFn_compMeasurePreserving f h).trans (h.quasiMeasurePreserving.ae hf)

variable [DecidableEq I] [DecidableEq J]

theorem StandardCoupling.exponential_pairing (h : StandardCoupling μ X Y S)
    (s : I → ℝ) (t : J → ℝ) :
    ⟪gaussianPullback h.fst (wickVector s), gaussianPullback h.snd (wickVector t)⟫ =
      ⟪gaussianTransform I (wickVector s),
        tensorTransfer S h.bound (gaussianTransform J (wickVector t))⟫ := by
  rw [gaussianTransform_wick, gaussianTransform_wick, tensorTransfer_exp,
    exponentialTensor_inner, ← h.wick, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianPullback_ae h.fst (wickVector_ae s),
    gaussianPullback_ae h.snd (wickVector_ae t)] with ω hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, Function.comp_apply, mul_comm]

/-- Pairing formula (4.5) in the finite-dimensional setting. -/
theorem StandardCoupling.pairing (h : StandardCoupling μ X Y S)
    (f : WhiteL2 I) (g : WhiteL2 J) :
    ⟪gaussianPullback h.fst f, gaussianPullback h.snd g⟫ =
      ⟪gaussianTransform I f, tensorTransfer S h.bound (gaussianTransform J g)⟫ := by
  let A := (gaussianPullback h.fst).toContinuousLinearMap
  let B := (gaussianPullback h.snd).toContinuousLinearMap
  let U := (gaussianTransform I).toContinuousLinearMap
  let V := (tensorTransfer S h.bound).comp (gaussianTransform J).toContinuousLinearMap
  refine total_ext (wickVector_total J)
    (A := (innerSL ℝ (A f)).comp B) (B := (innerSL ℝ (U f)).comp V) ?_ g
  intro t
  change ⟪A f, B (wickVector t)⟫ = ⟪U f, V (wickVector t)⟫
  rw [real_inner_comm, real_inner_comm (V (wickVector t)) (U f)]
  refine total_ext (wickVector_total I) (A := (innerSL ℝ (B (wickVector t))).comp A)
    (B := (innerSL ℝ (V (wickVector t))).comp U) ?_ f
  intro s
  change ⟪B (wickVector t), A (wickVector s)⟫ = ⟪V (wickVector t), U (wickVector s)⟫
  rw [real_inner_comm, real_inner_comm (U (wickVector s)) (V (wickVector t))]
  exact h.exponential_pairing s t

/-- Janson (1997), Theorems 2.6, 4.5 and 4.9 in finite coordinates. -/
theorem gaussian_chaos_transfer (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : GaussianChaosTransfer Ω I J := by
  intro μ X Y S h f g
  refine ⟨gaussianCoeff_parseval f, gaussianCoeff_parseval g, ?_, fun _ hr hb ↦
    tensorPowerMap_le hb hr⟩
  rw [h.pairing]
  exact lp.hasSum_inner (𝕜 := ℝ) (gaussianTransform I f)
    (tensorTransfer S h.bound (gaussianTransform J g))

end ELU
