/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.BerryEsseen.Statement
public import ELU.Asymptotics.NormalApproximation.CharacteristicComparison
public import ELU.Asymptotics.NormalApproximation.CubicSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Berry–Esseen inequality at unit variance

Feller, volume II, XVI.5 (5.16)–(5.26). Choose a cutoff inversely
proportional to the total third absolute moment. On this interval the
product estimate is exponentially damped. The comparison and smoothing
errors are both linear in the third absolute moment.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Finset
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {X : Fin m → Ω → ℝ}

/-- The characteristic function comparison on the truncated frequency interval. -/
theorem berryEsseen_frequency (hi : iIndepFun X μ) (h : ∀ i, MemLp (X i) 3 μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0) (hv : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) :
    let r := ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ
    ∀ t ∈ Ioc 0 (1 / (4 * r)),
      ‖charFun (μ.map (fun ω ↦ ∑ i, X i ω)) t - charFun (gaussianReal 0 1) t‖ ≤
        4 * r * t ^ 3 * exp (-(1 / 4) * t ^ 2) := by
  intro r t ht
  have hr : 0 < r := sum_third_pos h (hv.symm ▸ zero_lt_one)
  have hg : charFun (gaussianReal 0 1) t = (exp (-1 * t ^ 2 / 2) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have he := charFun_sum_gaussian_error hi h hm ht.1.le
  dsimp only at he
  rw [hv] at he
  rw [hg]
  refine he.trans ?_
  have ht' := (le_div_iff₀ (by positivity : 0 < 4 * r)).mp ht.2
  have hb : -1 * t ^ 2 / 2 + r * t ^ 3 ≤ -(1 / 4) * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg t)]
  have hp := ht.1
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb)
    (by positivity : 0 ≤ 4 * (r * t ^ 3))).trans_eq (by ring)

/-- A single constant works for all standardized independent families. -/
theorem berryEsseen_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Type*} [MeasurableSpace S]
      (P : Measure S) [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → S → ℝ),
      iIndepFun Y P → (∀ i, MemLp (Y i) 3 P) → (∀ i, (∫ ω, Y i ω ∂P) = 0) →
      (∑ i, ∫ ω, Y i ω ^ 2 ∂P) = 1 → ∀ x : ℝ,
      |cdf (P.map (fun ω ↦ ∑ i, Y i ω)) x - cdf (gaussianReal 0 1) x| ≤
        C * ∑ i, ∫ ω, |Y i ω| ^ 3 ∂P := by
  obtain ⟨C, hC, hc⟩ := gaussian_fourier_cubic (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨8 * C, by positivity, ?_⟩
  intro S _ P _ n Y hi h hm hv x
  let r := ∑ i, ∫ ω, |Y i ω| ^ 3 ∂P
  have hr : 0 < r := sum_third_pos h (hv.symm ▸ zero_lt_one)
  let f := fun ω ↦ ∑ i, Y i ω
  have hf : Integrable f P :=
    integrable_finsetSum _ fun i _ ↦ (h i).integrable (by norm_num)
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hj : Integrable id (P.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).mpr hf
  refine (hc (P.map f) hj (by positivity : 0 < 1 / (4 * r))
    (by positivity : 0 ≤ 4 * r) (berryEsseen_frequency hi h hm hv) x).trans_eq ?_
  change C * (4 * r + 1 / (1 / (4 * r))) = 8 * C * r
  rw [one_div, one_div, inv_inv]
  ring

end ELU
