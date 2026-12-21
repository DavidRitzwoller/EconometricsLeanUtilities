/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.QuadraticLevelTail
public import ELU.Probability.Gaussian.Moments.GaussianProductExpansion
public import ELU.Probability.Gaussian.GramMatrices.GaussianGramLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite exponential bounds for weighted Gaussian products
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
  {w : Fin d → ℝ} {C ρ L a : ℝ}

theorem gaussianProduct_weighted_tail (hc : 0 < C) (hw : ∀ j, |w j| ≤ C)
    (hr : |ρ| ≤ 1) (hl : 0 < L) :
    (Measure.pi (fun _ : Fin d ↦ standardPair)).real
      {z | 8 * quadraticLevel d L <
        |∑ j, w j / (2 * C) * standardizedProduct ρ (z j)|} ≤ 2 * exp (-L) := by
  have hm : Measurable (standardizedProduct ρ) := by
    unfold standardizedProduct gaussianProduct
    fun_prop
  have hi := iIndepFun_pi (μ := fun _ : Fin d ↦ standardPair)
    (X := fun _ ↦ standardizedProduct ρ) (fun _ ↦ hm.aemeasurable)
  have hx : CubicCgf standardPair (standardizedProduct ρ) (1 / 4) 56 :=
    fun _ ht ↦ standardizedProduct_expansion hr ht
  have ht := localQuadraticMGF_weighted (w := fun j ↦ w j / (2 * C)) hi
    (fun j ↦ (hm.comp (measurable_pi_apply j)).aemeasurable)
    (fun j ↦ hx.identDistrib ((HasLaw.id.identDistrib
      (measurePreserving_eval (fun _ : Fin d ↦ standardPair) j).hasLaw).comp hm))
    (fun j ↦ by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * C), div_le_iff₀ (by positivity)]
      linarith [hw j])
  rw [Fintype.card_fin] at ht
  exact ht.level_tail hl

theorem gaussianGram_bound (hc : 0 < C) (hw : ∀ j, |w j| ≤ C)
    (hr : |ρ| ≤ 1) (hl : 0 < L) (ha : 0 ≤ a) (z : Fin d → ℝ × ℝ)
    (hz : |∑ j, w j / (2 * C) * standardizedProduct ρ (z j)| ≤ 8 * quadraticLevel d L) :
    |gaussianGram w a ρ z| ≤ C * |a * ρ| + 32 * C * a * quadraticLevel d L / d := by
  have hs : 0 < √(1 + ρ ^ 2) := by positivity
  have hs' : √(1 + ρ ^ 2) ≤ 2 := by
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num, by nlinarith [sq_abs ρ, abs_nonneg ρ]⟩
  have hq := quadraticLevel_pos d hl
  have he : (∑ j, w j * gaussianProduct ρ (z j)) =
      ρ * (∑ j, w j) + (2 * C * √(1 + ρ ^ 2)) *
        ∑ j, w j / (2 * C) * standardizedProduct ρ (z j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold standardizedProduct
    field_simp
    ring
  have hw' := (abs_sum_le_sum_abs w univ).trans (sum_le_sum (s := univ) (fun j _ ↦ hw j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hw'
  rw [gaussianGram, he, mul_add, abs_mul a ρ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg ha,
      abs_of_nonneg (Nat.cast_nonneg d)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (abs_nonneg ρ))
      (by positivity : 0 ≤ a / (d : ℝ))).trans ?_
    by_cases hd : d = 0
    · rw [hd, Nat.cast_zero, div_zero, zero_mul]
      positivity
    · field_simp
      exact le_of_eq (by ring)
  · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg ha,
      abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos (by positivity : 0 < 2 * C * √(1 + ρ ^ 2))]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2 * C)) hz
      (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ a / (d : ℝ))).trans_eq ?_
    ring

end ELU
