/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.EventCovariance
import Mathlib.Tactic.Ring

/-!
# Transport of covariance bounds by event probability differences
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem eventCov_distance (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s t : Set Ω) :
    |eventCov ν s t - eventCov μ s t| ≤
      |ν.real (s ∩ t) - μ.real (s ∩ t)| + |ν.real s - μ.real s| + |ν.real t - μ.real t| := by
  have he : eventCov ν s t - eventCov μ s t =
      (ν.real (s ∩ t) - μ.real (s ∩ t) + (ν.real s - μ.real s) * (-ν.real t)) +
        (ν.real t - μ.real t) * (-μ.real s) := by unfold eventCov; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
  · rw [abs_mul, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one

/-- Use a uniform probability comparison three times. -/
theorem eventCov_distance_le {b : ℝ}
    (h : ∀ E : Set Ω, MeasurableSet E → |ν.real E - μ.real E| ≤ b)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |eventCov ν s t - eventCov μ s t| ≤ 3 * b := by
  refine (eventCov_distance μ ν s t).trans ?_
  rw [show 3 * b = b + b + b by ring]
  exact add_le_add (add_le_add (h _ (hs.inter ht)) (h _ hs)) (h _ ht)

end ELU
