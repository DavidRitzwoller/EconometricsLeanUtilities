/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.CoordinateEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conditional second moments for separate sites

The components may share an arbitrary background set. Cross products
vanish upon integrating out one of the two distinguished sites.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- Each member has a distinguished centered site and omits its peers. -/
structure Separate (μ : Measure Ω) (W : ι → Ω → E) (H : Finset ι)
    (F : ι → Ω → ℝ) : Prop where
  lp : ∀ i, MemLp (F i) 2 μ
  zero : ∀ i, μ[F i | others W i] =ᵐ[μ] 0
  absent : ∀ i ∈ H, F i = 0
  off : ∀ i ∉ H, F i ≠ 0 → ∀ j, j ≠ i → Measurable[others W i] (F j)

variable {H : Finset ι} {F : ι → Ω → ℝ}

/-- Conditional Pythagorean identity for separate sites. -/
theorem Separate.square (h : Sample μ W) (hx : Separate μ W H F) :
    μ[(∑ i, F i) ^ 2 | info W H] =ᵐ[μ] ∑ i, μ[F i ^ 2 | info W H] := by
  have hi i j : Integrable (F i * F j) μ := (hx.lp i).integrable_mul (hx.lp j)
  have hz i j (hn : j ≠ i) : μ[F i * F j | info W H] =ᵐ[μ] 0 := by
    by_cases he : i ∈ H
    · rw [hx.absent i he,zero_mul,condExp_zero]
    by_cases h₀ : F i = 0
    · rw [h₀,zero_mul,condExp_zero]
    have ht := (condExp_mul_of_stronglyMeasurable_right (hx.off i he h₀ j hn).stronglyMeasurable
      (hi i j) ((hx.lp i).integrable one_le_two)).trans ((hx.zero i).mul EventuallyEq.rfl)
    rw [zero_mul] at ht
    refine (condExp_condExp_of_le (info_others he) (h.le _)).symm.trans
      ((condExp_congr_ae ht).trans ?_)
    rw [condExp_zero]
  have he i : μ[F i * ∑ j, F j | info W H] =ᵐ[μ] μ[F i ^ 2 | info W H] := by
    rw [mul_sum,sq]
    refine (condExp_finsetSum (s := univ) (fun j _ ↦ hi i j) _).trans ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hz i j)] with w hw
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ hw j hj)]
  rw [sq,sum_mul]
  have hf := memLp_finsetSum' univ fun i _ ↦ hx.lp i
  refine (condExp_finsetSum (s := univ) (fun i _ ↦ (hx.lp i).integrable_mul hf) _).trans ?_
  filter_upwards [ae_all_iff.mpr he] with w hw
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦ hw i

omit [IsProbabilityMeasure μ] in
theorem Separate.smul (hx : Separate μ W H F) (a : ι → ℝ) :
    Separate μ W H (fun i ↦ a i • F i) := by
  refine ⟨fun i ↦ (hx.lp i).const_smul _,fun i ↦ ?_,fun i hi ↦ ?_,
    fun i hi h₀ j hj ↦ measurable_const.mul
      (hx.off i hi (fun e ↦ h₀ (by rw [e,smul_zero])) j hj)⟩
  · refine (condExp_smul _ _ _).trans ?_
    filter_upwards [hx.zero i] with w hw
    rw [Pi.smul_apply,hw,Pi.zero_apply,smul_zero]
  · rw [hx.absent i hi,smul_zero]

theorem Separate.weighted (h : Sample μ W) (hx : Separate μ W H F)
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    μ[(∑ i, a i • F i) ^ 2 | info W H] ≤ᵐ[μ] ∑ i, μ[F i ^ 2 | info W H] := by
  have he i : μ[(a i • F i) ^ 2 | info W H] ≤ᵐ[μ] μ[F i ^ 2 | info W H] := by
    apply condExp_mono (show Integrable ((a i • F i) ^ 2) μ from
      ((hx.lp i).const_smul _).integrable_sq) (show Integrable (F i ^ 2) μ from
        (hx.lp i).integrable_sq)
    refine Eventually.of_forall fun w ↦ ?_
    simp only [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha i))
  refine ((hx.smul a).square h).le.trans ?_
  filter_upwards [ae_all_iff.mpr he] with w hw
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_le_sum fun i _ ↦ hw i

theorem Separate.mass_le (h : Sample μ W) (hx : Separate μ W H F)
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    mass μ (∑ i, a i • F i) ≤ energy μ F := by
  have ht := integral_mono_ae integrable_condExp
    (integrable_finsetSum' univ fun _ _ ↦ integrable_condExp) (hx.weighted h ha)
  simp only [Finset.sum_apply] at ht
  rw [integral_condExp (h.le _),integral_finsetSum _ fun _ _ ↦ integrable_condExp] at ht
  simp_rw [integral_condExp (h.le _)] at ht
  exact ht

end ELU.FiniteOrder
