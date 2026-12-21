/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.SelectionCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moments of selection counts by row
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U : I → I → Set Ω}
  {A : Ω → Matrix I I ℝ} {B : ℝ} {s : ℕ}

noncomputable def rowSquareSum (M : Matrix I I ℝ) : ℝ := ∑ i, (∑ j, M i j) ^ 2

theorem SelectionMatrix.count_lp (ha : SelectionMatrix A U) :
    MemLp (fun ω ↦ selectionCount (A ω)) 2 μ :=
  memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ ha.entry_lp i j

theorem SelectionMatrix.rows_integrable (ha : SelectionMatrix A U) :
    Integrable (fun ω ↦ rowSquareSum (A ω)) μ :=
  integrable_finsetSum _ fun i _ ↦
    (memLp_finsetSum _ fun j _ ↦ ha.entry_lp (μ := μ) i j).integrable_sq

theorem SelectionMatrix.rows_mean (ha : SelectionMatrix A U) :
    (∫ ω, rowSquareSum (A ω) ∂μ) = ∑ i, ∑ j, ∑ k, μ.real (U i j ∩ U i k) := by
  have hi (i j k) : Integrable (fun ω ↦ A ω i j * A ω i k) μ :=
    (ha.entry_lp i j).integrable_mul (ha.entry_lp i k)
  have he (ω : Ω) : rowSquareSum (A ω) = ∑ i, ∑ j, ∑ k, A ω i j * A ω i k := by
    simp only [rowSquareSum, sq, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hi i j k)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi i j k)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ hi i j k)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hm (ω : Ω) : A ω i j * A ω i k = (U i j ∩ U i k).indicator (1 : Ω → ℝ) ω := by
    rw [ha.entry, ha.entry]
    by_cases h : ω ∈ U i j <;> by_cases g : ω ∈ U i k <;> simp [h, g]
  simp_rw [hm]
  exact integral_indicator_one ((ha.event i j).inter (ha.event i k))

/-- A triple with a nonzero edge costs at most one. Sum the three edge
indicators separately to cover all such triples, including repeated indices. -/
theorem SelectionMatrix.rows_bound [DecidableEq I] (ha : SelectionMatrix A U)
    (a : I → I → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s) (hb : 0 ≤ B)
    (hz : ∀ i j k, a i j = 0 → a i k = 0 → a j k = 0 → μ.real (U i j ∩ U i k) ≤ B) :
    (∫ ω, rowSquareSum (A ω) ∂μ) ≤ (Fintype.card I : ℝ) ^ 3 * B +
      3 * (Fintype.card I : ℝ) ^ 2 * ((s : ℝ) + 1) := by
  have he (i j k) : μ.real (U i j ∩ U i k) ≤
      B + entrySupport (a i j) + entrySupport (a i k) + entrySupport (a j k) := by
    have h : μ.real (U i j ∩ U i k) ≤ 1 := measureReal_le_one
    have h1 := entrySupport_nonneg (a i j)
    have h2 := entrySupport_nonneg (a i k)
    have h3 := entrySupport_nonneg (a j k)
    by_cases u : a i j = 0
    · by_cases v : a i k = 0
      · by_cases w : a j k = 0
        · linarith [hz i j k u v w]
        · rw [show entrySupport (a j k) = 1 by simp [entrySupport, w]]; linarith
      · rw [show entrySupport (a i k) = 1 by simp [entrySupport, v]]; linarith
    · rw [show entrySupport (a i j) = 1 by simp [entrySupport, u]]; linarith
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := by unfold n; positivity
  have hr (i j) : (∑ k, μ.real (U i j ∩ U i k)) ≤
      n * (B + entrySupport (a i j)) + ((s : ℝ) + 1) + ((s : ℝ) + 1) := by
    refine (sum_le_sum fun k _ ↦ he i j k).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold n
    linarith [sum_entrySupport (a i) i (hs i), sum_entrySupport (a j) j (hs j)]
  have ht (i) : (∑ j, ∑ k, μ.real (U i j ∩ U i k)) ≤
      n * (n * B + (s + 1 : ℝ)) + 2 * n * ((s : ℝ) + 1) := by
    refine (sum_le_sum fun j _ ↦ hr i j).trans ?_
    simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have ht := mul_le_mul_of_nonneg_left (sum_entrySupport (a i) i (hs i)) hn
    unfold n at *
    linarith
  rw [ha.rows_mean]
  refine (sum_le_sum fun i _ ↦ ht i).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, n]
  exact le_of_eq (by ring)

end ELU
