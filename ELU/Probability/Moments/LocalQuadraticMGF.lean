/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.AllMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local quadratic bounds for real moment generating functions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {d : ℕ}

/-- Local transform control on a fixed neighborhood of zero. -/
def LocalQuadraticMGF (μ : Measure Ω) (X : Ω → ℝ) (d : ℕ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 / 4 →
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧
    (∫ ω, exp (t * X ω) ∂μ) ≤ exp (4 * d * t ^ 2)

theorem LocalQuadraticMGF.allMoments (h : LocalQuadraticMGF μ X d) :
    AllMoments μ X := by
  have ht : 0 ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 4)) fun t he ↦ ?_
    exact (h t (abs_le.mpr ⟨he.1.le, he.2.le⟩)).1
  intro p hp
  simpa only [ENNReal.coe_toNNReal hp] using memLp_of_mem_interior_integrableExpSet ht p.toNNReal

theorem LocalQuadraticMGF.abs_exp (h : LocalQuadraticMGF μ X d)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Integrable (fun ω ↦ exp (t * |X ω|)) μ ∧
      (∫ ω, exp (t * |X ω|) ∂μ) ≤ 2 * exp (4 * d * t ^ 2) := by
  obtain ⟨hi, hb⟩ := h t ht
  obtain ⟨hi', hb'⟩ := h (-t) (by simpa using ht)
  have he := integrable_exp_mul_abs hi hi'
  refine ⟨he, ?_⟩
  rw [neg_sq] at hb'
  rw [two_mul]
  refine le_trans ?_ (add_le_add hb hb')
  rw [← integral_add hi hi']
  refine integral_mono he (hi.add hi') fun ω ↦ ?_
  rcases le_total 0 (X ω) with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- A common square-integrable envelope for two arguments. No
independence is required. -/
theorem LocalQuadraticMGF.envelope (hx : LocalQuadraticMGF μ X d)
    (hy : LocalQuadraticMGF μ Y d) :
    MemLp (fun ω ↦ exp ((|X ω| + |Y ω|) / 16)) 2 μ := by
  have hm := hx.allMoments.integrable.aemeasurable
  have hn := hy.allMoments.integrable.aemeasurable
  have he := ((hm.norm.add hn.norm).div_const (16 : ℝ)).exp
  apply (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr
  have ht : |(1 / 4 : ℝ)| ≤ 1 / 4 := by norm_num
  refine ((hx.abs_exp ht).1.add (hy.abs_exp ht).1).mono' (he.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← Real.exp_add]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_total |X ω| |Y ω| with h | h
  · exact le_add_of_nonneg_of_le (exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le

end ELU
