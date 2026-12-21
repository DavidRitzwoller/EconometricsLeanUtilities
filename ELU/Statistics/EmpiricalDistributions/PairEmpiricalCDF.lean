/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalCDF
public import ELU.Probability.Conditional.PairVariance
public import ELU.Probability.Conditional.EventCovariance
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Distribution functions of observations indexed by ordered pairs
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Include both orders, including the diagonal. -/
theorem empiricalCDF_pair (X : I × I → ℝ) (x : ℝ) :
    empiricalCDF X x =
      (∑ i, ∑ j, if X (i,j) ≤ x then (1 : ℝ) else 0) / (Fintype.card I : ℝ) ^ 2 := by
  simp only [empiricalCDF, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sq]

theorem integral_empiricalCDF {X : Ω → I → ℝ} (hm : ∀ i, Measurable (fun ω ↦ X ω i))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℝ) :
    (∫ ω, empiricalCDF (X ω) x ∂μ) =
      (∑ i, μ.real {ω | X ω i ≤ x}) / Fintype.card I := by
  let s := fun i ↦ {ω | X ω i ≤ x}
  have hs (i : I) : MeasurableSet (s i) := measurableSet_le (hm i) measurable_const
  have he (i : I) (ω : Ω) : (if X ω i ≤ x then (1 : ℝ) else 0) =
      (s i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp only [Set.indicator, s, Set.mem_ofPred_eq]
  simp only [empiricalCDF, he]
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (hs i))]
  exact congrArg (fun a ↦ a / (Fintype.card I : ℝ)) (sum_congr rfl fun i _ ↦
    integral_indicator_one (hs i))

theorem variance_empiricalCDF_pair {X : Ω → I × I → ℝ}
    (hm : ∀ p, Measurable (fun ω ↦ X ω p)) (x : ℝ) :
    Var[fun ω ↦ empiricalCDF (X ω) x; μ] =
      (∑ i, ∑ j, ∑ k, ∑ l, eventCov μ {ω | X ω (i,j) ≤ x} {ω | X ω (k,l) ≤ x}) /
        (Fintype.card I : ℝ) ^ 4 := by
  let s := fun i j ↦ {ω | X ω (i,j) ≤ x}
  have hs (i j : I) : MeasurableSet (s i j) := measurableSet_le (hm _) measurable_const
  let Z := fun i j ↦ (s i j).indicator (fun _ ↦ (1 : ℝ))
  have hz (i j : I) : MemLp (Z i j) 2 μ :=
    (memLp_const _).indicator (hs i j).nullMeasurableSet
  have he (i j k l : I) : eventCov μ (s i j) (s k l) = cov[Z i j, Z k l; μ] :=
    eventCov_eq_indicator (hs i j) (hs k l)
  have h := variance_pair_average hz
  simp_rw [← he] at h
  simpa only [empiricalCDF_pair, Z, Set.indicator, s, Set.mem_ofPred_eq] using h

end ELU
