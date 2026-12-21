/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.ExponentialTilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Scaled cumulants on varying probability spaces

The scale tends to infinity. Each fixed parameter must eventually give a
finite exponential moment. No simultaneous domain for all parameters at
a fixed sample size is required.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} {X : (i : T) → Ω i → ℝ}
    {v : T → ℝ} {r : ℝ → ℝ}

/-- Finite real limiting cumulants with integrability at each fixed parameter
for sufficiently late indices. -/
structure ScaledCgf (l : Filter T) (μ : (i : T) → Measure (Ω i))
    (X : (i : T) → Ω i → ℝ) (v : T → ℝ) (r : ℝ → ℝ) : Prop where
  speed : Tendsto v l atTop
  finite : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun ω ↦ exp (v i * t * X i ω)) (μ i)
  limit : ∀ t : ℝ, Tendsto (fun i ↦ cgf (X i) (μ i) (v i * t) / v i) l (𝓝 (r t))

/-- Exponential tilting shifts the limiting cumulant function by the tilt
parameter and subtracts its value at that parameter. -/
theorem ScaledCgf.tilt [∀ i, IsProbabilityMeasure (μ i)]
    (h : ScaledCgf l μ X v r) (t : ℝ) :
    ScaledCgf l (fun i ↦ (μ i).tilted (fun ω ↦ v i * t * X i ω)) X v
      (fun u ↦ r (t + u) - r t) := by
  refine ⟨h.speed, ?_, ?_⟩
  · intro u
    filter_upwards [h.finite t, h.finite (t + u)] with i ht hu
    rw [integrable_exp_tilted_iff ht, ← mul_add]
    exact hu
  · intro u
    refine ((h.limit (t + u)).sub (h.limit t)).congr' ?_
    filter_upwards [h.finite t, h.finite (t + u)] with i ht hu
    simp only [mul_add] at hu
    rw [cgf_tilted_eq ht hu, mul_add, sub_div]

/-- The exponential Chernoff bound vanishes when its normalized exponent
has a strictly negative limit. -/
theorem ScaledCgf.exp_bound_zero (h : ScaledCgf l μ X v r) {t b : ℝ} (hb : r t < t * b) :
    Tendsto (fun i ↦ exp (-(v i * t) * b + cgf (X i) (μ i) (v i * t))) l (𝓝 0) := by
  have hc := (h.limit t).sub_const (t * b)
  have he := hc.neg_mul_atTop (sub_neg.mpr hb) h.speed
  refine (Real.tendsto_exp_atBot.comp he).congr' ?_
  filter_upwards [h.speed.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply, sub_mul, div_mul_cancel₀ _ hi.ne']
  congr 1
  ring

/-- Negating the statistic reflects the limiting generating function. -/
theorem ScaledCgf.neg (h : ScaledCgf l μ X v r) :
    ScaledCgf l μ (fun i ↦ -X i) v (fun t ↦ r (-t)) := by
  refine ⟨h.speed, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [Pi.neg_apply, mul_neg, neg_mul] using h.finite (-t)
  · simpa only [cgf_neg, mul_neg] using h.limit (-t)

section Finite

variable [∀ i, IsFiniteMeasure (μ i)]

/-- Upper tails vanish beyond a positive supporting slope. -/
theorem ScaledCgf.upper_zero (h : ScaledCgf l μ X v r) {t b : ℝ} (ht : 0 < t)
    (hb : r t < t * b) :
    Tendsto (fun i ↦ (μ i).real {ω | b ≤ X i ω}) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (h.exp_bound_zero hb)
  filter_upwards [h.finite t, h.speed.eventually (eventually_gt_atTop 0)] with i hi hv
  exact measure_ge_le_exp_cgf b (mul_pos hv ht).le hi

/-- Lower tails vanish beyond a negative supporting slope. -/
theorem ScaledCgf.lower_zero (h : ScaledCgf l μ X v r) {t b : ℝ} (ht : t < 0)
    (hb : r t < t * b) :
    Tendsto (fun i ↦ (μ i).real {ω | X i ω ≤ b}) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (h.exp_bound_zero hb)
  filter_upwards [h.finite t, h.speed.eventually (eventually_gt_atTop 0)] with i hi hv
  exact measure_le_le_exp_cgf b (mul_neg_of_pos_of_neg hv ht).le hi

end Finite

/-- Two strict supporting inequalities for the shifted limit put at least
half of the tilted mass between the indicated endpoints eventually. -/
theorem ScaledCgf.tilt_interval [∀ i, IsProbabilityMeasure (μ i)]
    (h : ScaledCgf l μ X v r) {t a b u w : ℝ} (hu : u < 0) (hw : 0 < w)
    (ha : r (t + u) - r t < u * a) (hb : r (t + w) - r t < w * b) :
    ∀ᶠ i in l, (1 / 2 : ℝ) ≤ ((μ i).tilted (fun ω ↦ v i * t * X i ω)).real
      {ω | a ≤ X i ω ∧ X i ω ≤ b} := by
  let ν := fun i ↦ (μ i).tilted (fun ω ↦ v i * t * X i ω)
  have hl := (h.tilt t).lower_zero hu ha
  have hr := (h.tilt t).upper_zero hw hb
  filter_upwards [h.finite t, hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with i hi hl' hr'
  have : IsProbabilityMeasure (ν i) := isProbabilityMeasure_tilted
    (f := fun ω ↦ v i * t * X i ω) hi
  let L := {ω | X i ω ≤ a}
  let R := {ω | b ≤ X i ω}
  let S := {ω | a ≤ X i ω ∧ X i ω ≤ b}
  have hall : Set.univ ⊆ (L ∪ R) ∪ S := by
    intro ω _
    by_cases hl : X i ω ≤ a
    · exact Or.inl (Or.inl hl)
    by_cases hr : b ≤ X i ω
    · exact Or.inl (Or.inr hr)
    exact Or.inr ⟨le_of_not_ge hl, le_of_not_ge hr⟩
  have he := (measureReal_mono (μ := ν i) hall).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [probReal_univ] at he
  change (ν i).real L < 1 / 4 at hl'
  change (ν i).real R < 1 / 4 at hr'
  change 1 / 2 ≤ (ν i).real S
  linarith

end ELU
