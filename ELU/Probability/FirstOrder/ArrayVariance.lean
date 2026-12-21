/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.LocalVariance
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two distinguished coordinates

Apply the one-coordinate estimate first to rows and then to entries.
The projected rows are regrouped by columns. Their final projections
are constants, which make no contribution to the variance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

variable {F : ι → Ω → ℝ}

theorem variance_of_constant_ae {X : Ω → ℝ} {c : ℝ}
    (e : X =ᵐ[μ] fun _ ↦ c) : Var[X; μ] = 0 := by
  rw [variance_congr e, variance_eq_integral measurable_const.aemeasurable]
  simp

theorem variance_omitted_const (h : Sample μ W) (hf : ∀ i, LocalSum μ W 4 (F i))
    (he : ∀ i, ∃ c : ℝ, μ[F i | others W i] =ᵐ[μ] fun _ ↦ c) :
    Var[∑ i, F i; μ] ≤ 8 * energy μ F := by
  choose c hc using he
  have eq : (∑ i, omitted μ W F i) =ᵐ[μ] fun _ ↦ ∑ i, c i := by
    filter_upwards [ae_all_iff.mpr hc] with w hw
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ hw i
  simpa only [variance_of_constant_ae eq, mul_zero, add_zero] using variance_by_omission h hf

/-- Variance bound with an explicit cost for the two families of single projections. -/
theorem variance_matrix (h : Sample μ W) {X : ι → ι → Ω → ℝ}
    (hx : ∀ i j, LocalSum μ W 4 (X i j))
    (he : ∀ i j, ∃ c : ℝ, μ[μ[X i j | others W i] | others W j] =ᵐ[μ] fun _ ↦ c) :
    Var[∑ i, ∑ j, X i j; μ] ≤ 64 * (∑ i, ∑ j, mass μ (X i j)) +
      16 * (∑ i, mass μ (∑ j, μ[X i j | others W j])) +
      16 * (∑ j, mass μ (∑ i, μ[X i j | others W i])) := by
  let F := fun i ↦ ∑ j, X i j
  let Y := fun i j ↦ μ[X i j | others W i]
  let G := fun j ↦ ∑ i, Y i j
  have hg i j : LocalSum μ W 4 (Y i j) := LocalSum.project h (hx i j) i
  have hG j : LocalSum μ W 4 (G j) := LocalSum.sum fun i _ ↦ hg i j
  have h₀ j : ∃ c : ℝ, μ[G j | others W j] =ᵐ[μ] fun _ ↦ c := by
    choose c hc using fun i ↦ he i j
    refine ⟨∑ i, c i, (condExp_finsetSum (s := univ) (fun i _ ↦
      (hg i j).lp.integrable one_le_two) _).trans ?_⟩
    filter_upwards [ae_all_iff.mpr hc] with w hw
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ hw i
  have e : (∑ i, omitted μ W F i) =ᵐ[μ] ∑ j, G j := by
    have e₁ i : omitted μ W F i =ᵐ[μ] ∑ j, Y i j :=
      condExp_finsetSum (fun j _ ↦ (hx i j).lp.integrable one_le_two) _
    unfold G
    rw [sum_comm]
    filter_upwards [ae_all_iff.mpr e₁] with w hw
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ hw i
  have ht := variance_by_omission h (F := F) (fun i ↦ LocalSum.sum fun j _ ↦ hx i j)
  rw [variance_congr e] at ht
  have hi i : mass μ (F i) ≤ 8 * energy μ (X i) +
      2 * mass μ (∑ j, omitted μ W (X i) j) := by
    obtain ⟨A, ha, he', eq⟩ := leave_one_out h (hx i)
    have hm := active_sum_mass h ha (fun _ ↦ 1)
    simp only [one_smul, one_pow, one_mul] at hm
    have hU : mass μ (∑ j, total A j) ≤ 4 * energy μ (X i) :=
      hm.trans (mul_le_mul_of_nonneg_left he' (by norm_num))
    have ee : F i =ᵐ[μ] (∑ j, total A j) + ∑ j, omitted μ W (X i) j := by
      filter_upwards [ae_all_iff.mpr eq] with w hw
      simp only [F, Pi.add_apply, Finset.sum_apply, hw, sum_add_distrib]
    refine (le_of_eq (integral_congr_ae (ee.fun_comp (fun x ↦ x ^ 2)))).trans
      ((mass_add_bound (memLp_finsetSum' _ fun j _ ↦ ha.total_lp j)
        (memLp_finsetSum' _ fun j _ ↦ omitted_lp (hx i) j)).trans ?_)
    linarith only [hU]
  have hu := sum_le_sum (s := univ) fun i _ ↦ hi i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hu
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left (variance_omitted_const h hG h₀)
      (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_)
  unfold energy G Y omitted
  ring

end ELU.FiniteOrder
