/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianEventVector
public import ELU.Algebra.TensorProducts.TensorDifference
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Finite cross-covariance changes for Gaussian event indicators

The marginal laws and the events stay fixed. A common upper
probability bound enters through the two indicator norms.
-/

@[expose] public section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace ELU

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ}
  {S T : Matrix I J ℝ} {A : K → Matrix I J ℝ} {U : Set (I → ℝ)} {V : Set (J → ℝ)}
  {r b e p : ℝ}

/-- Tensor coefficients of a centered indicator. -/
noncomputable def eventTensor (hu : MeasurableSet U) : TensorSeries I :=
  gaussianTransform I (whiteIndicator hu)

theorem eventTensor_norm (hu : MeasurableSet U) (hp : (whiteGaussian I).real U ≤ p) :
    ‖eventTensor hu‖ ≤ √p := by
  rw [eventTensor, LinearIsometry.norm_map]
  exact (whiteIndicator_norm hu).trans (Real.sqrt_le_sqrt hp)

theorem eventTensor_low (hu : MeasurableSet U) (he : ∀ x, -x ∈ U ↔ x ∈ U)
    (m : ℕ) (hm : m < 2) : eventTensor hu m = 0 := by
  change gaussianCoeff I m (whiteIndicator hu) = 0
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · rw [gaussianCoeff_zero, whiteIndicator_mean, zero_smul]
  exact gaussianCoeff_odd (whiteIndicator_even hu he) odd_one

/-- Pair the two fixed coefficient vectors through the standardized cross block. -/
noncomputable def eventTransfer (hu : MeasurableSet U) (hv : MeasurableSet V)
    (h : EuclideanBound S 1) : ℝ :=
  ⟪eventTensor hu, tensorTransfer S h (eventTensor hv)⟫

theorem StandardCoupling.eventTransfer_eq [DecidableEq I] [DecidableEq J]
    (h : StandardCoupling μ X Y S) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    eventCov μ (X ⁻¹' U) (Y ⁻¹' V) = eventTransfer hu hv h.bound := by
  have := h.pair.joint.isProbabilityMeasure
  rw [coupled_eventCov h.fst h.snd hu hv, h.pairing]
  rfl

theorem eventTensor_inner_le (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hu' : (whiteGaussian I).real U ≤ p) (hv' : (whiteGaussian J).real V ≤ p)
    {z : TensorSeries I} {a : ℝ} (ha : 0 ≤ a) (hz : ‖z‖ ≤ a * ‖eventTensor hv‖) :
    |⟪eventTensor hu, z⟫| ≤ a * p := by
  have hp := measureReal_nonneg.trans hu'
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul (eventTensor_norm hu hu')
    (hz.trans (mul_le_mul_of_nonneg_left (eventTensor_norm hv hv') ha))
    (norm_nonneg _) (sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, mul_comm _ a, mul_assoc, Real.mul_self_sqrt hp]

theorem eventTransfer_change (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hv0 : ∀ x, -x ∈ V ↔ x ∈ V)
    (hu' : (whiteGaussian I).real U ≤ p) (hv' : (whiteGaussian J).real V ≤ p)
    (h : EuclideanBound S 1) (h' : EuclideanBound T 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (hb : 0 ≤ b) (hs' : EuclideanBound S b) (ht' : EuclideanBound T b)
    (he : 0 ≤ e) (hc : EuclideanBound (S - T) e) :
    |eventTransfer hu hv h - eventTransfer hu hv h'| ≤ 2 / (1 - r) * b * e * p := by
  have := sub_pos.mpr hr'
  rw [eventTransfer, eventTransfer, ← inner_sub_right]
  exact eventTensor_inner_le hu hv hu' hv' (by positivity)
    (tensorTransfer_change h h' hr hr' hs ht hb hs' ht' he hc (eventTensor_low hv hv0))

theorem eventTransfer_interaction (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hv0 : ∀ x, -x ∈ V ↔ x ∈ V)
    (hu' : (whiteGaussian I).real U ≤ p) (hv' : (whiteGaussian J).real V ≤ p)
    (h : EuclideanBound S 1) (h' : ∀ k, EuclideanBound (A k) 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : EuclideanBound S r) (huA : S = ∑ k, A k)
    (ht : ∀ k, EuclideanBound (A k) r)
    {u v : K → ℝ} (hb : ∀ k, 0 ≤ u k) (hd : ∀ k, EuclideanBound (A k) (u k))
    (hc : ∀ k, 0 ≤ v k) (he : ∀ k, EuclideanBound (S - A k) (v k)) :
    |eventTransfer hu hv h - ∑ k, eventTransfer hu hv (h' k)| ≤
      1 / (1 - r) * (∑ k, u k * v k) * p := by
  have := sub_pos.mpr hr'
  have hbc : 0 ≤ ∑ k, u k * v k := sum_nonneg fun k _ ↦ mul_nonneg (hb k) (hc k)
  unfold eventTransfer
  rw [← inner_sum, ← inner_sub_right]
  exact eventTensor_inner_le hu hv hu' hv' (by positivity)
    (tensorTransfer_interaction h h' hr hr' hs huA ht hb hd hc he (eventTensor_low hv hv0))

end ELU
