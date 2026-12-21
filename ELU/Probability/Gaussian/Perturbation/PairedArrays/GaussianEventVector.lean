/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Veraar.Theorem
public import ELU.Probability.Conditional.EventCovariance
import Mathlib.Tactic.Linarith

/-!
# Centered Gaussian event indicators
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace ELU

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ}
  {S : Matrix I J ℝ} {U : Set (I → ℝ)} {V : Set (J → ℝ)}

/-- The indicator less its exact standard Gaussian probability. -/
noncomputable def whiteIndicator {I : Type*} [Fintype I] {U : Set (I → ℝ)}
    (hu : MeasurableSet U) : WhiteL2 I :=
  (((memLp_const (μ := whiteGaussian I) (p := 2) (1 : ℝ)).indicator hu.nullMeasurableSet).sub
    (memLp_const ((whiteGaussian I).real U))).toLp _

theorem whiteIndicator_ae (hu : MeasurableSet U) :
    whiteIndicator hu =ᵐ[whiteGaussian I] fun x ↦
      U.indicator (fun _ ↦ (1 : ℝ)) x - (whiteGaussian I).real U :=
  MemLp.coeFn_toLp _


theorem unit_indicator_integral {W : Set Ω} (hw : MeasurableSet W) :
    (∫ x, W.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) = μ.real W :=
  integral_indicator_one hw

theorem whiteIndicator_mean (hu : MeasurableSet U) :
    ⟪wickVector (0 : I → ℝ), whiteIndicator hu⟫ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x - (whiteGaussian I).real U ∂whiteGaussian I := by
      apply integral_congr_ae
      filter_upwards [wickVector_ae 0, whiteIndicator_ae hu] with x hx hy
      simp [RCLike.inner_apply, hx, hy, wickExp]
    _ = 0 := by
      rw [integral_sub ((integrable_const _).indicator hu) (integrable_const _),
        unit_indicator_integral hu, integral_const]
      simp

theorem whiteIndicator_even (hu : MeasurableSet U) (he : ∀ x, -x ∈ U ↔ x ∈ U) :
    whiteReflection I (whiteIndicator hu) = whiteIndicator hu := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (whiteGaussian_neg I)).trans ?_
  filter_upwards [(whiteGaussian_neg I).quasiMeasurePreserving.ae (whiteIndicator_ae hu),
    whiteIndicator_ae hu] with x h1 h2
  simp only [Function.comp_apply] at *
  rw [h1, h2]
  by_cases hx : x ∈ U <;> simp [hx, he]

theorem whiteIndicator_pullback (h : MeasurePreserving X μ (whiteGaussian I))
    (hu : MeasurableSet U) :
    gaussianPullback h (whiteIndicator hu) =ᵐ[μ] fun ω ↦
      (X ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω - μ.real (X ⁻¹' U) := by
  rw [h.measureReal_preimage hu.nullMeasurableSet]
  refine (gaussianPullback_ae h (whiteIndicator_ae hu)).trans ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    by_cases hi : X ω ∈ U <;> simp [hi, Set.mem_preimage]

theorem coupled_eventCov [IsProbabilityMeasure μ] (hx : MeasurePreserving X μ (whiteGaussian I))
    (hy : MeasurePreserving Y μ (whiteGaussian J)) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    eventCov μ (X ⁻¹' U) (Y ⁻¹' V) =
      ⟪gaussianPullback hx (whiteIndicator hu), gaussianPullback hy (whiteIndicator hv)⟫ := by
  rw [eventCov_eq_indicator (hx.measurable hu) (hy.measurable hv), covariance, L2.inner_def,
    unit_indicator_integral (hx.measurable hu), unit_indicator_integral (hy.measurable hv)]
  apply integral_congr_ae
  filter_upwards [whiteIndicator_pullback hx hu, whiteIndicator_pullback hy hv] with ω h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem whiteIndicator_norm (hu : MeasurableSet U) :
    ‖whiteIndicator hu‖ ≤ √((whiteGaussian I).real U) := by
  have hi : MeasurePreserving (id : (I → ℝ) → (I → ℝ)) (whiteGaussian I) (whiteGaussian I) :=
    MeasurePreserving.id _
  have ht := coupled_eventCov hi hi hu hu
  rw [LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq, eventCov,
    Set.inter_self, Set.preimage_id] at ht
  rw [← Real.sqrt_sq (norm_nonneg (whiteIndicator hu)), ← ht]
  exact Real.sqrt_le_sqrt (sub_le_self _ (mul_self_nonneg _))

theorem StandardCoupling.event_bound [DecidableEq I] [DecidableEq J]
    (h : StandardCoupling μ X Y S) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (he : ∀ x, -x ∈ U ↔ x ∈ U) {r : ℝ} (hr : 0 ≤ r) (hb : EuclideanBound S r) :
    |eventCov μ (X ⁻¹' U) (Y ⁻¹' V)| ≤
      r ^ 2 * √((whiteGaussian I).real U) * √((whiteGaussian J).real V) := by
  have := h.pair.joint.isProbabilityMeasure
  rw [coupled_eventCov h.fst h.snd hu hv]
  refine (even_gaussian_contraction Ω I J h _ _ (whiteIndicator_mean hu)
    (whiteIndicator_mean hv) (.inl (whiteIndicator_even hu he)) r hr hb).trans ?_
  gcongr
  · exact whiteIndicator_norm _
  · exact whiteIndicator_norm _

end ELU
