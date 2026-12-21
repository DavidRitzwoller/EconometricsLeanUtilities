/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching centered Gaussian pairs by their covariance matrices

The joint law can be singular. Equality of every one-dimensional
linear image determines the joint law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}
    {a b c : ℝ}

/-- A centered Gaussian pair with specified variances and covariance. -/
structure GaussianPair (μ : Measure Ω) (X Y : Ω → ℝ) (a b c : ℝ) : Prop where
  gaussian : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) μ
  mean_left : μ[X] = 0
  mean_right : μ[Y] = 0
  var_left : Var[X; μ] = a
  var_right : Var[Y; μ] = b
  cov : cov[X, Y; μ] = c

/-- Variance of a linear combination of two square-integrable variables. -/
theorem variance_linear_pair [IsFiniteMeasure μ] (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (s t : ℝ) :
    Var[fun ω ↦ s * X ω + t * Y ω; μ] =
      s ^ 2 * Var[X; μ] + 2 * (s * (t * cov[X, Y; μ])) + t ^ 2 * Var[Y; μ] := by
  rw [variance_fun_add (hx.const_mul s) (hy.const_mul t), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]

/-- The distribution of a linear functional depends only on the three
entries of the symmetric covariance matrix. -/
theorem GaussianPair.linear_map (h : GaussianPair μ X Y a b c)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    (μ.map (fun ω ↦ (X ω, Y ω))).map L =
      gaussianReal 0 (L (1, 0) ^ 2 * a + 2 * (L (1, 0) * (L (0, 1) * c)) +
        L (0, 1) ^ 2 * b).toNNReal := by
  have := h.gaussian.isProbabilityMeasure
  have hx := h.gaussian.fst.memLp_two
  have hy := h.gaussian.snd.memLp_two
  have he : L ∘ (fun ω ↦ (X ω, Y ω)) = fun ω ↦ L (1, 0) * X ω + L (0, 1) * Y ω := by
    funext ω
    have hd : (X ω, Y ω) = X ω • ((1, 0) : ℝ × ℝ) + Y ω • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [Function.comp_apply, hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (X ω), mul_comm (Y ω)]
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable h.gaussian.aemeasurable,
    (h.gaussian.map L).map_eq_gaussianReal, he, variance_linear_pair hx hy, h.var_left,
    h.var_right, h.cov, integral_add ((hx.const_mul _).integrable one_le_two)
      ((hy.const_mul _).integrable one_le_two),
    integral_const_mul, integral_const_mul, h.mean_left, h.mean_right, mul_zero, mul_zero, add_zero]

/-- Matching covariance matrices suffice for equality in law, even for
pairs defined on different probability spaces. -/
theorem GaussianPair.identDistrib (h : GaussianPair μ X Y a b c)
    (h' : GaussianPair ν X' Y' a b c) :
    IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) μ ν := by
  have := h.gaussian.isProbabilityMeasure
  have := h'.gaussian.isProbabilityMeasure
  refine ⟨h.gaussian.aemeasurable, h'.gaussian.aemeasurable, Measure.ext_of_charFunDual ?_⟩
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    h.linear_map, h'.linear_map]

/-- Cauchy–Schwarz for scalar covariance, obtained by removing the linear
prediction from the second variable. -/
theorem covariance_sq_le_of_pos [IsFiniteMeasure μ] (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ha : 0 < Var[X; μ]) : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have hp := variance_nonneg (fun ω ↦ -cov[X, Y; μ] * X ω + Var[X; μ] * Y ω) μ
  rw [variance_linear_pair hx hy] at hp
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [hp]

/-- Bound on the absolute correlation. -/
theorem GaussianPair.abs_corr_le (h : GaussianPair μ X Y a b c)
    (ha : 0 < a) (hb : 0 < b) : |c / (√a * √b)| ≤ 1 := by
  have := h.gaussian.isProbabilityMeasure
  have hsq := covariance_sq_le_of_pos h.gaussian.fst.memLp_two h.gaussian.snd.memLp_two
    (h.var_left.symm ▸ ha)
  rw [h.var_left, h.var_right, h.cov] at hsq
  rw [abs_div, abs_of_pos (by positivity : 0 < √a * √b),
    div_le_iff₀ (by positivity), one_mul]
  exact le_of_sq_le_sq (by rw [sq_abs, mul_pow, sq_sqrt ha.le, sq_sqrt hb.le]; exact hsq)
    (by positivity)

end ELU
