/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.WeightedLocalNorm
import Mathlib.Tactic.Linarith

/-!
# Measurable functions with an explicit second moment bound
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

/-- An upper bound on the square root of the second moment.
Membership rules out the default value of the real norm at infinity. -/
structure SecondBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (b : ℝ) : Prop where
  measurable : Measurable f
  mem : MemLp f 2 μ
  bound : lpNorm f 2 μ ≤ b

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω → ℝ} {a b c : ℝ}

theorem SecondBound.nonneg (hf : SecondBound μ f b) : 0 ≤ b :=
  lpNorm_nonneg.trans hf.bound

theorem SecondBound.mono (hf : SecondBound μ f b) (h : b ≤ c) : SecondBound μ f c :=
  ⟨hf.measurable, hf.mem, hf.bound.trans h⟩

theorem SecondBound.pullback (hf : SecondBound μ f b) {X : Ω' → Ω}
    (hx : MeasurePreserving X ν μ) : SecondBound ν (fun ω ↦ f (X ω)) b := by
  refine ⟨hf.measurable.comp hx.measurable, hf.mem.comp_measurePreserving hx, ?_⟩
  change (eLpNorm (f ∘ X) 2 ν).toReal ≤ b
  rw [eLpNorm_comp_measurePreserving hf.mem.aestronglyMeasurable hx]
  exact hf.bound

theorem SecondBound.of_le (hg : SecondBound μ g b) (hm : Measurable f)
    (h : ∀ x, |f x| ≤ g x) : SecondBound μ f b := by
  have he (x : Ω) : ‖f x‖ ≤ g x := by simpa only [Real.norm_eq_abs] using h x
  exact ⟨hm, hg.mem.mono hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (he x).trans (le_abs_self _)),
    (lpNorm_mono_real hg.mem he).trans hg.bound⟩

theorem SecondBound.add (hf : SecondBound μ f b) (hg : SecondBound μ g c) :
    SecondBound μ (fun ω ↦ f ω + g ω) (b + c) :=
  ⟨hf.measurable.add hg.measurable, hf.mem.add hg.mem,
    (lpNorm_add_le hf.mem one_le_two).trans (add_le_add hf.bound hg.bound)⟩

theorem SecondBound.scale (hf : SecondBound μ f b) (ha : 0 ≤ a) :
    SecondBound μ (fun ω ↦ a * f ω) (a * b) := by
  refine ⟨measurable_const.mul hf.measurable, hf.mem.const_mul _, ?_⟩
  rw [lpNorm_const_mul_real _ _ _ ha]
  exact mul_le_mul_of_nonneg_left hf.bound ha

variable [IsProbabilityMeasure μ]

theorem secondBound_const (ha : 0 ≤ a) : SecondBound μ (fun _ ↦ a) a := by
  refine ⟨measurable_const, memLp_const _, ?_⟩
  rw [lpNorm_const (by norm_num) (NeZero.ne μ)]
  simp [abs_of_nonneg ha]

theorem secondBound_probability (hm : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hi : (∫ x, f x ∂μ) ≤ b) : SecondBound μ f (√b) := by
  have ht := (secondBound_const (μ := μ) zero_le_one).of_le hm fun x ↦ by
    rw [abs_of_nonneg (h x).1]
    exact (h x).2
  refine ⟨hm, ht.mem, ?_⟩
  rw [lpNorm_two_eq_sqrt_integral ht.mem.aestronglyMeasurable]
  refine sqrt_le_sqrt ((integral_mono ht.mem.integrable_sq (ht.mem.integrable one_le_two)
    (fun x ↦ ?_)).trans hi)
  change f x ^ 2 ≤ f x
  rw [sq]
  exact mul_le_of_le_one_right (h x).1 (h x).2

end ELU
