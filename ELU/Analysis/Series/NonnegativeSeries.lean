/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Integrating a nonnegative real series under a geometric majorant
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℕ → Ω → ℝ} {G : Ω → ℝ} {A : ℝ}

/-- A pointwise nonnegative series with a summable series of integrals
has an integrable sum. -/
theorem integrable_nonnegative_series (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n ω, 0 ≤ F n ω) (hs : Summable fun n ↦ ∫ ω, F n ω ∂μ)
    (he : ∀ ω, HasSum (fun n ↦ F n ω) (G ω)) (hg : AEStronglyMeasurable G μ) :
    Integrable G μ := by
  have hp : 0 ≤ᵐ[μ] G := .of_forall fun ω ↦
    (tsum_nonneg fun n ↦ hn n ω).trans_eq (he ω).tsum_eq
  apply (lintegral_ofReal_ne_top_iff_integrable hg hp).mp
  have ht (ω : Ω) : ENNReal.ofReal (G ω) = ∑' n, ENNReal.ofReal (F n ω) := by
    rw [← (he ω).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hn n ω) (he ω).summable]
  simp_rw [ht]
  rw [lintegral_tsum (fun n ↦ (hi n).aemeasurable.ennreal_ofReal)]
  have hh (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) = ENNReal.ofReal (∫ ω, F n ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))).symm
  simp_rw [hh]
  exact hs.tsum_ofReal_ne_top

theorem integral_geometric_series_le (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n ω, 0 ≤ F n ω) (hb : ∀ n, (∫ ω, F n ω ∂μ) ≤ A * (1 / 2) ^ n)
    (he : ∀ ω, HasSum (fun n ↦ F n ω) (G ω)) (hg : AEStronglyMeasurable G μ) :
    Integrable G μ ∧ (∫ ω, G ω ∂μ) ≤ 2 * A := by
  have ha := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)).mul_left A
  have hs := ha.summable.of_nonneg_of_le (fun n ↦ integral_nonneg (hn n)) hb
  refine ⟨integrable_nonnegative_series hi hn hs he hg, ?_⟩
  have hs' : Summable (fun n ↦ ∫ ω, ‖F n ω‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _ _)] using hs
  have ht := integral_tsum_of_summable_integral_norm hi hs'
  simp_rw [fun ω ↦ (he ω).tsum_eq] at ht
  rw [← ht]
  exact (hs.tsum_le_tsum hb ha.summable).trans_eq (ha.tsum_eq.trans (by ring))

end ELU
