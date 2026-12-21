/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.GartnerEllis.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lower bound by tilting at an exposed point

For an exposed point one plus a positive increment, the shifted law puts
asymptotically all its mass within that increment. Undo the exponential
tilt on this interval as in Dembo and Zeitouni, (2.3.13)–(2.3.15).
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : (i : T) → Ω i → ℝ} {v : T → ℝ}

/-- At each fixed positive increment the tilted interval bound transfers
to the original upper tail. -/
theorem gartnerEllis_tilt_lower (hm : ∀ i, Measurable (X i))
    (h : ScaledCgf l μ X v (fun t ↦ t ^ 2 / 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, 0 < (μ i).real {ω | 1 ≤ X i ω} ∧
      cgf (X i) (μ i) (v i * (1 + δ)) / v i - (1 + δ) * (1 + 2 * δ) +
        log (1 / 2) / v i ≤ log ((μ i).real {ω | 1 ≤ X i ω}) / v i := by
  have ht := h.tilt_interval (t := 1 + δ) (a := 1) (b := 1 + 2 * δ)
    (neg_lt_zero.mpr hδ) hδ (by nlinarith [sq_pos_of_pos hδ]) (by nlinarith [sq_pos_of_pos hδ])
  filter_upwards [ht, h.finite (1 + δ), h.speed.eventually (eventually_gt_atTop 0)]
    with i hti hi hv
  let s := {ω | 1 ≤ X i ω ∧ X i ω ≤ 1 + 2 * δ}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const (hm i)).inter (measurableSet_le (hm i) measurable_const)
  have hsub : s ⊆ {ω | 1 ≤ X i ω} := fun _ hω ↦ hω.1
  have hb (ω : Ω i) (hω : ω ∈ s) :
      v i * (1 + δ) * X i ω ≤ v i * (1 + δ) * (1 + 2 * δ) :=
    mul_le_mul_of_nonneg_left hω.2 (by positivity)
  obtain ⟨hp, hl⟩ := log_mass_ge_of_tilt hi hs hsub hb (by norm_num : (0 : ℝ) < 1 / 2) hti
  refine ⟨hp, le_trans ?_ (div_le_div_of_nonneg_right hl hv.le)⟩
  exact le_of_eq (by field_simp)

/-- Sending the exposed point down to one gives the lower large deviation
bound for each level strictly below minus one half. -/
theorem gartnerEllis_upper_tail_lower (hm : ∀ i, Measurable (X i))
    (h : ScaledCgf l μ X v (fun t ↦ t ^ 2 / 2)) {c : ℝ} (hc : c < -(1 / 2)) :
    ∀ᶠ i in l, 0 < (μ i).real {ω | 1 ≤ X i ω} ∧
      c < log ((μ i).real {ω | 1 ≤ X i ω}) / v i := by
  let δ := min (1 / 2) ((-(1 / 2) - c) / 5)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hu : δ ≤ 1 / 2 := min_le_left _ _
  have hv : δ ≤ (-(1 / 2) - c) / 5 := min_le_right _ _
  have he : c < (1 + δ) ^ 2 / 2 - (1 + δ) * (1 + 2 * δ) + 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hu hδ.le]
  have ht := ((h.limit (1 + δ)).sub_const ((1 + δ) * (1 + 2 * δ))).add
    (h.speed.const_div_atTop (log (1 / 2)))
  filter_upwards [gartnerEllis_tilt_lower hm h hδ, ht.eventually (lt_mem_nhds he)] with i hi hi'
  exact ⟨hi.1, lt_of_lt_of_le hi' hi.2⟩

end ELU
