/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Convergence to zero on varying probability spaces

This feasibility interface uses mathlib's event-measure convention, allowing
the sample space and law to depend on `n`. Its fixed-space bridge is exactly
`TendstoInMeasure` with a measurable real sequence and zero limit.

The random-scale lemma is a sufficient-condition result: a deterministic
positive scale may shrink, but the random denominator must dominate a positive
constant times that scale almost everywhere at each `n`. This does not assert
that the paper's normalizers satisfy that hypothesis, and it introduces no
project-wide stochastic-order notation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ELU

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Convergence to zero in probability for a sequence on possibly varying sample
spaces. The event measures are extended nonnegative reals; measurability is
included explicitly rather than inferred from a well-typed tail expression. -/
structure ArrayTendstoInProbabilityZero (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X : (n : ℕ) → Ω n → ℝ) : Prop where
  aemeasurable : ∀ n, AEMeasurable (X n) (μ n)
  tails : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ μ n {ω | ε ≤ |X n ω|}) atTop (𝓝 0)

/-- The zero sequence converges on any sequence of probability spaces. -/
theorem array_tendsto_zero_zero (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] :
    ArrayTendstoInProbabilityZero μ (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ aemeasurable_const, fun ε hε ↦ ?_⟩
  simpa only [abs_zero, not_le.mpr hε, Set.ofPred_false, measure_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- An ordinary deterministic sequence tending to zero also converges in
probability when viewed on any sequence of probability spaces. -/
theorem array_tendsto_zero_const (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) :
    ArrayTendstoInProbabilityZero μ (fun n _ ↦ b n) := by
  refine ⟨fun _ ↦ aemeasurable_const, fun ε hε ↦ ?_⟩
  have habs : Tendsto (fun n ↦ |b n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hb
  apply tendsto_const_nhds.congr'
  filter_upwards [habs.eventually_lt_const hε] with n hn
  simp only [not_le.mpr hn, Set.ofPred_false, measure_empty]

/-- On a common probability space, the array interface is precisely mathlib's
convergence in measure to zero together with explicit measurability. -/
theorem array_tendsto_zero_iff_tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (X : ℕ → Ω₀ → ℝ) :
    ArrayTendstoInProbabilityZero (fun _ ↦ μ) X ↔
      (∀ n, AEMeasurable (X n) μ) ∧ TendstoInMeasure μ X atTop (fun _ ↦ 0) := by
  constructor
  · intro h
    refine ⟨h.aemeasurable, ?_⟩
    rw [tendstoInMeasure_iff_norm]
    simpa only [sub_zero, Real.norm_eq_abs] using h.tails
  · rintro ⟨hX, h⟩
    refine ⟨hX, ?_⟩
    rw [tendstoInMeasure_iff_norm] at h
    simpa only [sub_zero, Real.norm_eq_abs] using h

/-- Changing a measurable variable on sets whose probabilities vanish preserves
convergence to zero. This is a generic tool for later good-design-event arguments. -/
theorem array_tendsto_zero_of_rare_disagreement
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → ℝ)
    (hX : ArrayTendstoInProbabilityZero μ X)
    (hY : ∀ n, AEMeasurable (Y n) (μ n))
    (hdisagree : Tendsto (fun n ↦ μ n {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) :
    ArrayTendstoInProbabilityZero μ Y := by
  refine ⟨hY, fun ε hε ↦ ?_⟩
  have hbound : Tendsto (fun n ↦ μ n {ω | X n ω ≠ Y n ω} +
      μ n {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
    simpa only [add_zero] using hdisagree.add (hX.tails ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
  · intro n
    exact zero_le
  · intro n
    calc
      μ n {ω | ε ≤ |Y n ω|} ≤
          μ n ({ω | X n ω ≠ Y n ω} ∪ {ω | ε ≤ |X n ω|}) := by
        apply measure_mono
        intro ω hω
        by_cases hXY : X n ω = Y n ω
        · apply Or.inr
          change ε ≤ |X n ω|
          rw [hXY]
          exact hω
        · exact Or.inl hXY
      _ ≤ μ n {ω | X n ω ≠ Y n ω} + μ n {ω | ε ≤ |X n ω|} := measure_union_le _ _

/-- A normalized negligible remainder stays negligible after division by a
measurable random scale bounded below by `c * a n`. The deterministic scale
`a n` may tend to zero; positivity prevents total division from hiding a bad scale. -/
theorem array_tendsto_zero_div_of_scaled_lower_bound
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (R S : (n : ℕ) → Ω n → ℝ) (a : ℕ → ℝ) (c : ℝ)
    (hR : ∀ n, AEMeasurable (R n) (μ n))
    (hS : ∀ n, AEMeasurable (S n) (μ n))
    (ha : ∀ n, 0 < a n) (hc : 0 < c)
    (hLower : ∀ n, ∀ᵐ ω ∂μ n, c * a n ≤ S n ω)
    (hsmall : ArrayTendstoInProbabilityZero μ (fun n ω ↦ R n ω / a n)) :
    ArrayTendstoInProbabilityZero μ (fun n ω ↦ R n ω / S n ω) := by
  refine ⟨fun n ↦ (hR n).div (hS n), ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hsmall.tails (ε * c) (mul_pos hε hc))
  · intro n
    exact zero_le
  · intro n
    apply measure_mono_ae
    filter_upwards [hLower n] with ω hLowerω
    intro hω
    have hSpos : 0 < S n ω := lt_of_lt_of_le (mul_pos hc (ha n)) hLowerω
    change ε ≤ |R n ω / S n ω| at hω
    change ε * c ≤ |R n ω / a n|
    rw [abs_div, abs_of_pos hSpos, le_div_iff₀ hSpos] at hω
    rw [abs_div, abs_of_pos (ha n), le_div_iff₀ (ha n)]
    calc
      ε * c * a n = ε * (c * a n) := mul_assoc _ _ _
      _ ≤ ε * S n ω := mul_le_mul_of_nonneg_left hLowerω (le_of_lt hε)
      _ ≤ |R n ω| := hω

end ELU
