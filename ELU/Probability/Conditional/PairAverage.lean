/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Conditional expectations and norms of ordered pair averages
-/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
namespace ELU

variable {Ω I : Type*} [Fintype I] {X Y : I → I → Ω → ℝ}

/-- Average over all ordered pairs, with the diagonal. -/
noncomputable def pairAverage (X : I → I → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, ∑ j, X i j ω) / (Fintype.card I : ℝ) ^ 2

theorem pairAverage_smul (X : I → I → Ω → ℝ) :
    pairAverage X = ((Fintype.card I : ℝ) ^ 2)⁻¹ • (∑ i, ∑ j, X i j) := by
  funext ω
  simp only [pairAverage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_inv_mul]

theorem pairAverage_add (X Y : I → I → Ω → ℝ) :
    pairAverage (fun i j ω ↦ X i j ω + Y i j ω) = pairAverage X + pairAverage Y := by
  funext ω
  simp only [pairAverage, Pi.add_apply, sum_add_distrib, add_div]

theorem pairAverage_sub (X Y : I → I → Ω → ℝ) :
    pairAverage (fun i j ω ↦ X i j ω - Y i j ω) = pairAverage X - pairAverage Y := by
  funext ω
  simp only [pairAverage, Pi.sub_apply, sum_sub_distrib, sub_div]

variable {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

theorem memLp_pairAverage (h : ∀ i j, MemLp (X i j) p μ) :
    MemLp (pairAverage X) p μ := by
  rw [pairAverage_smul]
  exact (memLp_finsetSum' univ fun i _ ↦ memLp_finsetSum' univ fun j _ ↦
    h i j).const_smul _

theorem condExp_pairAverage (h : ∀ i j, Integrable (X i j) μ)
    (he : ∀ i j, μ[X i j | m] =ᵐ[μ] Y i j) :
    μ[pairAverage X | m] =ᵐ[μ] pairAverage Y := by
  rw [pairAverage_smul, pairAverage_smul, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (condExp_smul _ _ _).trans ?_
  have hc := condExp_finsetSum (s := univ) (f := fun a : I × I ↦ X a.1 a.2)
    (fun a _ ↦ h a.1 a.2) m
  filter_upwards [hc, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (he i)] with ω hω eω
  simp only [Pi.smul_apply, hω, Finset.sum_apply, eω]

theorem lpNorm_pairAverage_le (h : ∀ i j, MemLp (X i j) p μ) (hp : 1 ≤ p) :
    lpNorm (pairAverage X) p μ ≤
      (∑ i, ∑ j, lpNorm (X i j) p μ) / (Fintype.card I : ℝ) ^ 2 := by
  rw [pairAverage_smul, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((Fintype.card I : ℝ) ^ 2)⁻¹), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (lpNorm_sum_le (fun i _ ↦ memLp_finsetSum' univ (fun j _ ↦ h i j)) hp).trans
    (sum_le_sum fun i _ ↦ lpNorm_sum_le (fun j _ ↦ h i j) hp)

/-- A common envelope on the terms applies unchanged to their average. -/
theorem lpNorm_pairAverage_uniform (h : ∀ i j, MemLp (X i j) p μ) (hp : 1 ≤ p)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ i j, lpNorm (X i j) p μ ≤ B) :
    lpNorm (pairAverage X) p μ ≤ B := by
  refine (lpNorm_pairAverage_le h hp).trans ?_
  have ht := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ he i j
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, ← mul_assoc, ← sq] at ht
  by_cases hn : Fintype.card I = 0
  · simpa [hn] using hb
  exact (div_le_iff₀' (by positivity)).mpr ht

end ELU
