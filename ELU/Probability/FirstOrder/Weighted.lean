/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.Additive
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted second moments

Two deterministic uses of the absolute row bound control the projection terms.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

variable {K : ι → ι → ℝ} {m : ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem weighted_mass {F : ι → Ω → ℝ} (hf : ∀ j, MemLp (F j) 2 μ)
    {a : ι → ℝ} (ha : ∑ j, |a j| ≤ m) :
    mass μ (∑ j, a j • F j) ≤ m * ∑ j, |a j| * mass μ (F j) := by
  have hi j (_ : j ∈ univ) := (hf j).integrable_sq.const_mul |a j|
  have ht : MemLp (∑ j, a j • F j) 2 μ :=
    memLp_finsetSum' _ fun j _ ↦ (hf j).const_smul _
  have hb := (integrable_finsetSum _ hi).const_mul m
  refine (integral_mono ht.integrable_sq hb ?_).trans_eq ?_
  · intro w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun j ↦ |a j|)
      (g := fun j ↦ |a j| * F j w ^ 2) (fun j _ ↦ abs_nonneg _) (fun j _ ↦ by positivity)
      (fun j _ ↦ by rw [mul_pow, ← mul_assoc, ← sq, sq_abs])).trans
        (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ ↦ by positivity))
  · rw [integral_const_mul, integral_finsetSum _ hi]
    simp only [integral_const_mul, mass]

omit [DecidableEq ι] in
theorem weight_cost (hk : Weights K m) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, ∑ j, |K i j| * (p i + p j)) ≤ 2 * m * ∑ i, p i := by
  have he : (∑ i, ∑ j, |K i j| * p j) = ∑ i, ∑ j, |K i j| * p i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hk.symm j i]
  have hb : (∑ i, ∑ j, |K i j| * p i) ≤ m * ∑ i, p i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hk.row i) (hp i)
  simp only [mul_add, sum_add_distrib, he]
  linarith

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem entry_cost (hk : Weights K m) {F : ι → ι → Ω → ℝ}
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ i j, i ≠ j → mass μ (F i j) ≤ p i + p j) :
    (∑ i, ∑ j, mass μ (K i j • F i j)) ≤ 2 * m * ∑ i, p i := by
  refine le_trans ?_ (weight_cost hk p hp)
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  rw [mass_smul]
  by_cases e : i = j
  · simp [e, hk.diagonal]
  rw [← sq_abs, sq]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hk.entry i j))
    (he i j e) (mass_pos _ _) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem omitted_cost (hk : Weights K m) {F : ι → ι → Ω → ℝ}
    (hf : ∀ i j, LocalSum μ W 4 (F i j)) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ i j, i ≠ j → mass μ (μ[F i j | others W j]) ≤ p i + p j) :
    (∑ i, mass μ (∑ j, μ[K i j • F i j | others W j])) ≤
      m * (2 * m * ∑ i, p i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_cost hk p hp) hk.nonneg)
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have eq : (∑ j, μ[K i j • F i j | others W j]) =ᵐ[μ]
      ∑ j, K i j • μ[F i j | others W j] := by
    filter_upwards [ae_all_iff.mpr fun j ↦ condExp_smul (K i j) (F i j) (others W j)]
      with w hw
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun j _ ↦ hw j
  rw [show mass μ _ = mass μ _ from integral_congr_ae (eq.fun_comp (fun x ↦ x^2))]
  refine (weighted_mass (fun j ↦ omitted_lp (hf i) j) (hk.row i)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) hk.nonneg)
  by_cases e : i = j
  · simp [e, hk.diagonal]
  exact mul_le_mul_of_nonneg_left (he i j e) (abs_nonneg _)

theorem weighted_variance (h : Sample μ W) (hk : Weights K m) {F : ι → ι → Ω → ℝ}
    (hf : ∀ i j, LocalSum μ W 4 (F i j)) (hs : ∀ i j, F i j = F j i)
    (he : ∀ i j, i ≠ j → ∃ c : ℝ,
      μ[μ[F i j | others W i] | others W j] =ᵐ[μ] fun _ ↦ c)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i j, i ≠ j → mass μ (F i j) ≤ p i + p j)
    (hb : ∀ i j, i ≠ j → mass μ (μ[F i j | others W i]) ≤ q i + q j) :
    Var[∑ i, ∑ j, K i j • F i j; μ] ≤
      128 * m * (∑ i, p i) + 64 * m ^ 2 * ∑ i, q i := by
  have hc i j : ∃ c : ℝ,
      μ[μ[K i j • F i j | others W i] | others W j] =ᵐ[μ] fun _ ↦ c := by
    by_cases e : i = j
    · exact ⟨0, by
        rw [e, hk.diagonal, zero_smul, condExp_zero, condExp_zero]
        exact EventuallyEq.rfl⟩
    obtain ⟨c, ec⟩ := he i j e
    exact ⟨K i j * c, (condExp_congr_ae (condExp_smul _ _ _)).trans
      ((condExp_smul _ _ _).trans (ec.const_smul _))⟩
  have hm := variance_matrix h (fun i j ↦ (hf i j).scale (K i j)) hc
  have hd := omitted_cost hk hf q hq (fun i j e ↦ by
    rw [hs i j, add_comm]
    exact hb j i e.symm)
  have eq : (∑ j, mass μ (∑ i, μ[K i j • F i j | others W i])) =
      ∑ i, mass μ (∑ j, μ[K i j • F i j | others W j]) := by
    refine sum_congr rfl fun j _ ↦ congrArg (mass μ) (sum_congr rfl fun i _ ↦ ?_)
    rw [hk.symm i j, hs i j]
  rw [eq] at hm
  linarith only [hm, hd, entry_cost hk p hp ha]

end ELU.FiniteOrder
