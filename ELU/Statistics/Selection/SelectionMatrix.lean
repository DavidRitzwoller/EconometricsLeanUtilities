/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.IndicatorMatrix
public import ELU.Probability.Conditional.EventCovariance
public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Tactic.Ring

/-!
# Traces of random selection matrices
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped symmDiff
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : I → I → Set Ω}
  {A B : Ω → Matrix I I ℝ} {M : Matrix I I ℝ} {D q : ℝ}

/-- An event description of each entry of a symmetric binary matrix. -/
structure SelectionMatrix (A : Ω → Matrix I I ℝ) (U : I → I → Set Ω) : Prop where
  choice : MatrixChoice A
  event : ∀ i j, MeasurableSet (U i j)
  entry : ∀ ω i j, A ω i j = (U i j).indicator 1 ω

theorem SelectionMatrix.entry_lp (ha : SelectionMatrix A U) (i j : I) :
    MemLp (fun ω ↦ A ω i j) 2 μ := by
  simp_rw [ha.entry]
  exact (memLp_const _).indicator (ha.event i j).nullMeasurableSet

omit [IsProbabilityMeasure μ] in
theorem SelectionMatrix.entry_mean (ha : SelectionMatrix A U) (i j : I) :
    (∫ ω, A ω i j ∂μ) = μ.real (U i j) := by
  simp_rw [ha.entry]
  exact integral_indicator_one (ha.event i j)

variable [Fintype I]

theorem SelectionMatrix.trace_mean (ha : SelectionMatrix A U) (hs : M.IsHermitian) :
    (∫ ω, (A ω * M).trace ∂μ) = ∑ i, ∑ j, M i j * μ.real (U i j) := by
  have he (ω : Ω) : (A ω * M).trace = ∑ i, ∑ j, M i j * A ω i j := by
    rw [trace_pair (A ω) M (fun i j ↦ hs.apply j i)]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_comm _ _
  have hi (i j : I) : Integrable (fun ω ↦ M i j * A ω i j) μ :=
    ((ha.entry_lp i j).const_mul _).integrable one_le_two
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  simp only [integral_const_mul, ha.entry_mean]

theorem SelectionMatrix.trace_mean_change (ha : SelectionMatrix A U) (hb : SelectionMatrix B V)
    (hs : M.IsHermitian) (hw : ∀ i, (∑ j, |M i j|) ≤ D) (hq : 0 ≤ q)
    (hp : ∀ i j, μ.real (U i j ∆ V i j) ≤ q) :
    |(∫ ω, (A ω * M).trace ∂μ) - ∫ ω, (B ω * M).trace ∂μ| ≤
      Fintype.card I * (D * q) := by
  rw [ha.trace_mean hs, hb.trace_mean hs]
  simp only [← sum_sub_distrib, ← mul_sub]
  exact abs_double_sum_mul_le_of_rows (fun i j ↦ M i j)
    (fun i j ↦ μ.real (U i j) - μ.real (V i j)) hw hq fun i j ↦
      (abs_measureReal_sub_le_measureReal_symmDiff (ha.event i j).nullMeasurableSet
        (hb.event i j).nullMeasurableSet).trans (hp i j)

theorem SelectionMatrix.trace_variance (ha : SelectionMatrix A U) (hs : M.IsHermitian) :
    Var[fun ω ↦ (A ω * M).trace; μ] =
      ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * eventCov μ (U i j) (U k l) := by
  have he (ω : Ω) : (A ω * M).trace = ∑ p : I × I, M p.1 p.2 * A ω p.1 p.2 := by
    rw [trace_pair (A ω) M (fun i j ↦ hs.apply j i), Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_comm _ _
  have hv := variance_fun_sum (μ := μ) (X := fun p : I × I ↦ fun ω ↦ M p.1 p.2 * A ω p.1 p.2)
    (fun p ↦ (ha.entry_lp _ _).const_mul _)
  have hc (i j k l) : cov[fun ω ↦ A ω i j, fun ω ↦ A ω k l; μ] =
      eventCov μ (U i j) (U k l) := by
    simp_rw [ha.entry]
    exact (eventCov_eq_indicator (ha.event i j) (ha.event k l)).symm
  simp_rw [he]
  rw [hv]
  simp only [Fintype.sum_prod_type, covariance_const_mul_left,
    covariance_const_mul_right, hc, mul_assoc, mul_left_comm]

theorem SelectionMatrix.trace_sparse [DecidableEq I] (ha : SelectionMatrix A U)
    (hs : M.IsHermitian) (hw : ∀ i, (∑ j, |M i j|) ≤ D)
    {s : ℕ} (a : I → I → ℝ) (hd : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hz : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 →
      eventCov μ (U i j) (U k l) = 0) :
    Var[fun ω ↦ (A ω * M).trace; μ] ≤ 4 * Fintype.card I * ((s : ℝ) + 1) * D ^ 2 := by
  rw [ha.trace_variance hs]
  exact (le_abs_self _).trans (dependent_quad_sum a (fun i j ↦ M i j)
    (fun i j k l ↦ eventCov μ (U i j) (U k l)) hd hw (fun i j ↦ hs.apply j i)
      (fun _ _ _ _ ↦ (abs_eventCov_le_left μ _ _).trans measureReal_le_one) hz)

end ELU
