/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.SelectionVariance
public import ELU.Statistics.Selection.SparseExceptions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counts for selection matrices with sparse dependence
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U : I → I → Set Ω}
  {A : Ω → Matrix I I ℝ} {p : ℝ} {s : ℕ}

/-- Total including diagonal entries and both orders of every pair. -/
noncomputable def selectionCount (A : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, A i j

theorem SelectionMatrix.count_mean (ha : SelectionMatrix A U) :
    (∫ ω, selectionCount (A ω) ∂μ) = ∑ i, ∑ j, μ.real (U i j) := by
  have hi (i j) := (ha.entry_lp (μ := μ) i j).integrable one_le_two
  unfold selectionCount
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  simp only [ha.entry_mean]

variable [DecidableEq I]

/-- The number of entries on the exceptional support is at most n(s+1). -/
theorem SelectionMatrix.count_bias (ha : SelectionMatrix A U)
    (a : I → I → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ i j, a i j = 0 → μ.real (U i j) = p) :
    |(∫ ω, selectionCount (A ω) ∂μ) - (Fintype.card I : ℝ) ^ 2 * p| ≤
      Fintype.card I * ((s : ℝ) + 1) := by
  have he := abs_double_sum_le_of_sparse a (fun i j ↦ μ.real (U i j) - p) hs
    (fun i j hi ↦ sub_eq_zero.mpr (hz i j hi)) zero_le_one (fun i j ↦
      abs_sub_le_iff.mpr ⟨(sub_le_self _ hp.1).trans measureReal_le_one,
        (sub_le_self _ measureReal_nonneg).trans hp.2⟩)
  rw [ha.count_mean]
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sq, mul_assoc] using he

/-- Bound one row of the covariance matrix by its own selection probability
times a bound on the number of possible neighbors. -/
theorem dependent_pair_mass (a : I → I → ℝ) (i j : I) (f : I → I → ℝ)
    (hs : ∀ u, #{k | k ≠ u ∧ a u k ≠ 0} ≤ s)
    (hp : 0 ≤ p) (hf : ∀ k l, |f k l| ≤ p)
    (hz : ∀ k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 → f k l = 0) :
    (∑ k, ∑ l, f k l) ≤ 4 * ((s : ℝ) + 1) * Fintype.card I * p := by
  rcases hp.eq_or_lt with h | h
  · have he (k l) := abs_nonpos_iff.mp ((hf k l).trans h.ge)
    simp [he, ← h]
  have he := dependent_pair_sum a (fun _ _ ↦ 1) i j (fun k l ↦ f k l / p) hs
    (D := Fintype.card I) (by simp) (by simp) (fun k l ↦ by
      rw [abs_div, abs_of_pos h, div_le_one h]
      exact hf k l) (fun k l h1 h2 h3 h4 ↦ by rw [hz k l h1 h2 h3 h4, zero_div])
  simp only [one_mul, ← sum_div] at he
  exact (div_le_iff₀ h).mp ((le_abs_self _).trans he)

theorem SelectionMatrix.count_variance (ha : SelectionMatrix A U)
    (a : I → I → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hz : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 →
      eventCov μ (U i j) (U k l) = 0) :
    Var[fun ω ↦ selectionCount (A ω); μ] ≤
      4 * ((s : ℝ) + 1) * Fintype.card I * ∫ ω, selectionCount (A ω) ∂μ := by
  let M : Matrix I I ℝ := Matrix.of (fun _ _ ↦ 1)
  have hm : M.IsHermitian := IsHermitian.ext (fun _ _ ↦ by simp [M])
  have he (ω : Ω) : (A ω * M).trace = selectionCount (A ω) := by
    simp [M, trace, Matrix.mul_apply, selectionCount]
  have hv := ha.trace_variance (μ := μ) hm
  simp_rw [he] at hv
  simp only [M, Matrix.of_apply, one_mul] at hv
  rw [hv, ha.count_mean, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ ↦ dependent_pair_mass a i j _ hs measureReal_nonneg
    (fun _ _ ↦ abs_eventCov_le_left μ _ _) (hz i j)

end ELU
