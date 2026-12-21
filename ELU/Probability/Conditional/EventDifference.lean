/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.EventCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of changes in two event indicators
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped symmDiff
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t u v : Set Ω}

/-- Four covariances for a coupled change from t to s and from v to u. -/
noncomputable def eventDifferenceCov (μ : Measure Ω) (s t u v : Set Ω) : ℝ :=
  eventCov μ s u - eventCov μ s v - (eventCov μ t u - eventCov μ t v)

theorem eventDifferenceCov_comm (μ : Measure Ω) (s t u v : Set Ω) :
    eventDifferenceCov μ s t u v = eventDifferenceCov μ u v s t := by
  unfold eventDifferenceCov eventCov
  rw [Set.inter_comm s u, Set.inter_comm s v, Set.inter_comm t u, Set.inter_comm t v]
  ring

variable [IsProbabilityMeasure μ]

theorem eventDifferenceCov_indicator (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : MeasurableSet u) (hv : MeasurableSet v) :
    eventDifferenceCov μ s t u v =
      cov[s.indicator (fun _ ↦ (1 : ℝ)) - t.indicator (fun _ ↦ (1 : ℝ)),
        u.indicator (fun _ ↦ (1 : ℝ)) - v.indicator (fun _ ↦ (1 : ℝ)); μ] := by
  rw [covariance_sub_sub ((memLp_const _).indicator hs.nullMeasurableSet)
    ((memLp_const _).indicator ht.nullMeasurableSet)
    ((memLp_const _).indicator hu.nullMeasurableSet)
    ((memLp_const _).indicator hv.nullMeasurableSet), eventDifferenceCov,
    ← eventCov_eq_indicator hs hu, ← eventCov_eq_indicator hs hv, ← eventCov_eq_indicator ht hu,
    ← eventCov_eq_indicator ht hv]
  ring

theorem eventCov_change_left (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    |eventCov μ s u - eventCov μ t u| ≤ 2 * μ.real (s ∆ t) := by
  have hi : (s ∩ u) ∆ (t ∩ u) ⊆ s ∆ t := by
    intro ω h
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at *
    tauto
  have h1 := (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) (hs.inter hu).nullMeasurableSet (ht.inter hu).nullMeasurableSet).trans
    (measureReal_mono hi)
  have h2 := mul_le_mul (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) hs.nullMeasurableSet ht.nullMeasurableSet)
    (measureReal_le_one (μ := μ) (s := u)) measureReal_nonneg measureReal_nonneg
  rw [mul_one] at h2
  rw [eventCov, eventCov, sub_sub_sub_comm, ← sub_mul, two_mul]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rwa [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ) (s := u))]

/-- A single crossing probability suffices even when all four indicators
are dependent. -/
theorem eventDifferenceCov_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u)
    (hv : MeasurableSet v) : |eventDifferenceCov μ s t u v| ≤ 4 * μ.real (s ∆ t) := by
  rw [eventDifferenceCov, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (eventCov_change_left μ hs ht hu)
    (eventCov_change_left μ hs ht hv)).trans_eq (by ring))

end ELU
