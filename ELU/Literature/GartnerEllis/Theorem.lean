/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.GartnerEllis.LowerBound
import Mathlib.Tactic.Linarith

/-!
# Gärtner–Ellis for a quadratic limiting cumulant and unit half-lines

The upper estimate is Chernoff's inequality at parameter one. The matching
lower estimate uses the exposed point argument. Reflection gives the other
half-line without an assumption of symmetry.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

/-- Logarithmic rate for the upper tail, including eventual positivity. -/
theorem gartnerEllis_upper_tail {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : (i : T) → Ω i → ℝ} {v : T → ℝ} (hm : ∀ i, Measurable (X i))
    (h : ScaledCgf l μ X v (fun t ↦ t ^ 2 / 2)) :
    (∀ᶠ i in l, 0 < (μ i).real {ω | 1 ≤ X i ω}) ∧
    Tendsto (fun i ↦ log ((μ i).real {ω | 1 ≤ X i ω}) / v i) l (𝓝 (-(1 / 2))) := by
  have hp := (gartnerEllis_upper_tail_lower hm h (by norm_num : (-1 : ℝ) < -(1 / 2))).mono
    fun _ hi ↦ hi.1
  refine ⟨hp, tendsto_order.mpr ⟨fun c hc ↦
    (gartnerEllis_upper_tail_lower hm h hc).mono (fun _ hi ↦ hi.2), ?_⟩⟩
  intro c hc
  have ht := (h.limit 1).sub_const 1
  have hc' : (1 : ℝ) ^ 2 / 2 - 1 < c := by linarith
  filter_upwards [hp, h.finite 1, h.speed.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds hc')] with i hip hi hv hi'
  have hl := log_le_log hip (measure_ge_le_exp_cgf 1 (mul_pos hv zero_lt_one).le hi)
  rw [log_exp, neg_mul, mul_one, mul_one] at hl
  simp only [mul_one] at hi'
  have hu := (div_le_div_of_nonneg_right hl hv.le)
  rw [add_div, neg_div, div_self hv.ne'] at hu
  exact lt_of_le_of_lt (by linarith only [hu]) hi'

/-- Dembo and Zeitouni, Theorem 2.3.6(c) and Remark (a), specialized to
the real quadratic limit and both closed unit half-lines. -/
theorem quadraticGartnerEllis (T : Type*) (Ω : T → Type*) [∀ i, MeasurableSpace (Ω i)] :
    QuadraticGartnerEllis T Ω := by
  intro l μ inst X v hm h
  obtain ⟨hp, hu⟩ := gartnerEllis_upper_tail hm h
  have hneg : ScaledCgf l μ (fun i ↦ -X i) v (fun t ↦ t ^ 2 / 2) := by
    simpa only [neg_sq] using h.neg
  obtain ⟨hq, hl⟩ := gartnerEllis_upper_tail (fun i ↦ (hm i).neg) hneg
  have he (y : ℝ) : 1 ≤ -y ↔ y ≤ -1 := by constructor <;> intro hy <;> linarith
  simp only [Pi.neg_apply, he] at hq hl
  exact ⟨hp.and hq, hu, hl⟩

end ELU
