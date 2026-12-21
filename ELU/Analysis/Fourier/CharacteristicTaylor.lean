/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic functions with a finite third absolute moment

The third derivative is bounded by the third absolute moment. Taylor
expansion about frequency zero then gives a finite error bound on the
whole nonnegative half-line.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Complex
namespace ELU

/-- The third derivative bound does not depend on the frequency. -/
theorem norm_third_charFun_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : MemLp id 3 ν) (t : ℝ) :
    ‖iteratedDeriv 3 (charFun ν) t‖ ≤ ∫ x, |x| ^ 3 ∂ν := by
  rw [iteratedDeriv_charFun (n := 3) (by simpa using h), norm_mul, norm_pow, norm_I,
    one_pow, one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
    ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one]

/-- Quadratic expansion for a centered observation without requiring
unit variance. The coefficient one half in the remainder comes from
the norm version of Taylor's theorem. -/
theorem charFun_quadratic_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : MemLp X 3 μ) (hm : (∫ ω, X ω ∂μ) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun (μ.map X) t - (1 - ((∫ ω, X ω ^ 2 ∂μ) : ℝ) * (t : ℂ) ^ 2 / 2)‖ ≤
      (∫ ω, |X ω| ^ 3 ∂μ) * t ^ 3 / 2 := by
  let ν := μ.map X
  have hx := h.aestronglyMeasurable.aemeasurable
  have hν : MemLp id 3 ν := (memLp_map_measure_iff
    (aestronglyMeasurable_id) hx).mpr h
  have hd : ContDiff ℝ 3 (charFun ν) :=
    contDiff_charFun (n := 3) (by simpa using hν)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < t + 1 by linarith)
  have he := taylor_mean_remainder_bound (n := 2) (f := charFun ν) (a := 0) (b := t + 1)
    (C := ∫ x, |x| ^ 3 ∂ν) (by norm_num; exact hd.contDiffOn)
    (show t ∈ Icc 0 (t + 1) from ⟨ht, by linarith⟩) (by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (by simpa using hd.contDiffAt) hy]
      exact norm_third_charFun_le hν y)
  have hu' : taylorWithinEval (charFun ν) 2 (Icc 0 (t + 1)) 0 t =
      taylorWithinEval (charFun ν) 2 univ 0 t := by
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < 3 := Finset.mem_range.mp hk
    rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv hu
      (hd.of_le (by exact_mod_cast hk'.le)).contDiffAt (left_mem_Icc.mpr (by linarith))]
  rw [hu'] at he
  unfold ν at he
  rw [taylorWithinEval_charFun_two_zero hx (hν.mono_exponent (by norm_num)), hm,
    ofReal_zero, zero_mul, zero_mul, add_zero, integral_map hx (by fun_prop)] at he
  simpa only [Pi.pow_apply, Nat.reduceAdd, sub_zero, Nat.factorial_two, Nat.cast_ofNat] using he

end ELU
