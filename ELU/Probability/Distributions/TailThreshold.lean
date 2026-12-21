/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Monotone

/-!
# Simultaneous tail thresholds

For a finite collection of atomless real statistics, the nonnegative thresholds
satisfying a common positive upper bound on all weak upper tails form a closed
ray. The distributions need not be identical or independent.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace ELU

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ}

/-- Continuity of the weak upper tail at any level having zero mass. -/
theorem continuousAt_upperTail (hm : Measurable X) {a : ℝ} (ha : ∀ᵐ ω ∂μ, X ω ≠ a) :
    ContinuousAt (fun t ↦ μ.real {ω | t ≤ X ω}) a := by
  have hs (t : ℝ) : MeasurableSet {ω | t ≤ X ω} := measurableSet_le measurable_const hm
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 a) (hs a) hs ?_)
  filter_upwards [ha] with ω hω
  rcases lt_or_gt_of_ne hω with h | h
  · filter_upwards [lt_mem_nhds h] with t ht
    exact iff_of_false (not_le.mpr ht) (not_le.mpr h)
  · filter_upwards [gt_mem_nhds h] with t ht
    exact iff_of_true (le_of_lt ht) h.le

/-- The upper tail vanishes without an atomlessness or moment assumption. -/
theorem tendsto_upperTail_zero (μ : Measure Ω) [IsFiniteMeasure μ] (hm : Measurable X) :
    Tendsto (fun t ↦ μ.real {ω | t ≤ X ω}) atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ μ {ω | t ≤ X ω}) atTop (𝓝 (μ ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun t ↦ measurableSet_le measurable_const hm)
    exact ae_of_all _ fun ω ↦ (eventually_gt_atTop (X ω)).mono fun _ ht ↦
      iff_of_false (not_le.mpr ht) (notMem_empty _)
  rw [measure_empty] at h
  exact (ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top μ _)).mpr h

/-- A finite family of weak upper-tail constraints defines a nonempty closed
ray. Its endpoint is included even if the tails have flat intervals. -/
theorem upperTail_threshold_ray [Finite ι] (Y : ι → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (ha : ∀ i a, ∀ᵐ ω ∂μ, Y i ω ≠ a) {q : ℝ} (hq : 0 < q) :
    let S := {t : ℝ | 0 ≤ t ∧ ∀ i, μ.real {ω | t ≤ Y i ω} ≤ q}
    S.Nonempty ∧ S = Ici (sInf S) := by
  intro S
  have hlarge : ∀ᶠ t in atTop, ∀ i, μ.real {ω | t ≤ Y i ω} ≤ q :=
    eventually_all.mpr fun i ↦ (tendsto_upperTail_zero μ (hm i)).eventually (ge_mem_nhds hq)
  have hne : S.Nonempty := ((eventually_ge_atTop 0).and hlarge).exists
  have hb : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hclosed : IsClosed S := by
    have heq : S = Ici 0 ∩ ⋂ i, {t : ℝ | μ.real {ω | t ≤ Y i ω} ≤ q} := by
      ext t
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun i ↦ isClosed_le
      (continuous_iff_continuousAt.mpr fun a ↦ continuousAt_upperTail (hm i) (ha i a))
        continuous_const)
  have hin := hclosed.csInf_mem hne hb
  refine ⟨hne, Set.ext fun t ↦ ⟨fun ht ↦ csInf_le hb ht, fun ht ↦ ?_⟩⟩
  exact ⟨hin.1.trans ht, fun i ↦ le_trans (measureReal_mono
    (fun _ hω ↦ le_trans (show sInf S ≤ t from ht) hω)) (hin.2 i)⟩

end ELU
