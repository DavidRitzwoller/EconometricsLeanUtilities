/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.PairEmpiricalCDF
public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Means and variances of empirical distributions with sparse dependence
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → I × I → ℝ}
  {s : ℕ} {x p e : ℝ}

theorem empiricalCDF_mean_error (a : I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hm : ∀ q, Measurable (fun ω ↦ X ω q)) (hp : p ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (hx : ∀ i j, a i j = 0 → |μ.real {ω | X ω (i, j) ≤ x} - p| ≤ e) :
    |(∫ ω, empiricalCDF (X ω) x ∂μ) - p| ≤ e + ((s : ℝ) + 1) / Fintype.card I := by
  let f := fun i j ↦ μ.real {ω | X ω (i, j) ≤ x}
  have h1 (i j : I) : |f i j - p| ≤ e + entrySupport (a i j) := by
    by_cases h : a i j = 0
    · simpa only [entrySupport, h, ite_true, add_zero] using hx i j h
    have hu : 0 ≤ f i j := measureReal_nonneg
    have hv : f i j ≤ 1 := measureReal_le_one
    simp only [entrySupport, ite_eq_right h]
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h2 (i : I) : ∑ j, |f i j - p| ≤ Fintype.card I * e + ((s : ℝ) + 1) := by
    refine (sum_le_sum fun j _ ↦ h1 i j).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add le_rfl (sum_entrySupport _ i (hs i))
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h3 := abs_double_sum_le_of_rows (fun i j ↦ f i j - p) h2
  have h4 : (∫ ω, empiricalCDF (X ω) x ∂μ) - p =
      (∑ i, ∑ j, (f i j - p)) / (Fintype.card I : ℝ) ^ 2 := by
    rw [integral_empiricalCDF hm]
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, f]
    field_simp
  rw [h4, abs_div, abs_of_nonneg (sq_nonneg (Fintype.card I : ℝ))]
  refine (div_le_div_of_nonneg_right h3 (sq_nonneg _)).trans_eq ?_
  field_simp

theorem empiricalCDF_variance_bound (a : I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hm : ∀ q, Measurable (fun ω ↦ X ω q))
    (hi : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 →
      IndepFun (fun ω ↦ X ω (i, j)) (fun ω ↦ X ω (k, l)) μ) (x : ℝ) :
    Var[fun ω ↦ empiricalCDF (X ω) x; μ] ≤ 4 * ((s : ℝ) + 1) / Fintype.card I := by
  let f := fun i j k l ↦ eventCov μ {ω | X ω (i, j) ≤ x} {ω | X ω (k, l) ≤ x}
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h1 (i j : I) :
      |∑ k, ∑ l, f i j k l| ≤ 4 * ((s : ℝ) + 1) * Fintype.card I := by
    have hh := dependent_pair_sum a (fun _ _ ↦ 1) i j (f i j) hs
      (D := (Fintype.card I : ℝ)) (by simp) (by intros; rfl)
      (fun k l ↦ (abs_eventCov_le_left _ _ _).trans measureReal_le_one)
      (fun k l h1 h2 h3 h4 ↦ eventCov_of_indep (hi i j k l h1 h2 h3 h4)
        measurableSet_Iic measurableSet_Iic)
    simpa only [one_mul] using hh
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) ≤
      ∑ _i : I, ∑ _j : I, 4 * ((s : ℝ) + 1) * Fintype.card I :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ (le_abs_self _).trans (h1 i j)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  rw [variance_empiricalCDF_pair hm]
  refine (div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)).trans_eq ?_
  field_simp

end ELU
