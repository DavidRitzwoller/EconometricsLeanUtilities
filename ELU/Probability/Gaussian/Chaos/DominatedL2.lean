/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Continuous maps on L² for measures bounded by a common measure

The same representative can be integrated against both dominated
measures. This lets a bound on a dense span pass to indicator tests.
-/

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

noncomputable def dominatedL2 (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure h).toLp _
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_add f g).filter_mono (ae_mono h))
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).filter_mono (ae_mono h)) }
    1 (by
      intro f
      rw [one_mul]
      change ‖((Lp.memLp f).mono_measure h).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ h))

theorem dominatedL2_ae (h : ν ≤ μ) (f : Lp ℝ 2 μ) : dominatedL2 h f =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

theorem dominatedL2_toLp (h : ν ≤ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    dominatedL2 h (hf.toLp f) = hg.toLp f := by
  apply Lp.ext
  exact ((dominatedL2_ae h _).trans
    (hf.coeFn_toLp.filter_mono (ae_mono h))).trans hg.coeFn_toLp.symm

variable [IsFiniteMeasure ν]

noncomputable def dominatedIntegral (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp _)).comp (dominatedL2 h)

theorem dominatedIntegral_eq (h : ν ≤ μ) (f : Lp ℝ 2 μ) :
    dominatedIntegral h f = ∫ x, f x ∂ν := by
  rw [dominatedIntegral, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp, dominatedL2_ae h f]
    with x h₁ h₂
  simp only [RCLike.inner_apply, h₁, h₂, conj_trivial, mul_one]

theorem dominatedIntegral_toLp (h : ν ≤ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    dominatedIntegral h (hf.toLp f) = ∫ x, f x ∂ν :=
  (dominatedIntegral_eq h _).trans
    (integral_congr_ae (hf.coeFn_toLp.filter_mono (ae_mono h)))

end ELU
