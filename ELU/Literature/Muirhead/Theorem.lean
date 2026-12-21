/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Muirhead.Statement
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian regression with a specified coefficient in each row

The proof follows the block triangular transformation of Muirhead,
Theorem 1.2.11(a), and leaves all means unrestricted.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

/-- The residual is independent of the entire regressor vector, even when
the regressor covariance is singular. -/
theorem muirhead_coordinateRegression (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] : GaussianCoordinateRegression Ω I J := by
  intro μ X Y k b hXY h R
  have := hXY.isProbabilityMeasure
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ b i • ContinuousLinearMap.proj (k i)
  let A := ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ)
  let B := ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ)
  have hRY : HasGaussianLaw (fun ω ↦ (fun i ↦ R i ω, fun j ↦ Y j ω)) μ :=
    hXY.map ((A - L.comp B).prod B)
  have hx (i : I) : MemLp (X i) 2 μ := (hXY.fst.eval i).memLp_two
  have hy (j : J) : MemLp (Y j) 2 μ := (hXY.snd.eval j).memLp_two
  have hr (i : I) : MemLp (R i) 2 μ := (hRY.fst.eval i).memLp_two
  have hz (i : I) (j : J) : cov[R i, Y j; μ] = 0 := by
    dsimp only [R]
    rw [covariance_fun_sub_left (hx i) ((hy (k i)).const_mul _) (hy j),
      covariance_const_mul_left, h i j, sub_self]
  refine ⟨hRY.fst, hRY.indepFun_of_covariance_eval hz, ?_, ?_⟩
  · intro i
    exact (integral_sub ((hx i).integrable one_le_two)
      (((hy (k i)).const_mul (b i)).integrable one_le_two)).trans
        (congrArg (fun z ↦ μ[X i] - z) (integral_const_mul (b i) (Y (k i))))
  · intro i l
    change cov[R i, fun ω ↦ X l ω - b l * Y (k l) ω; μ] = _
    rw [covariance_fun_sub_right (hr i) (hx l) ((hy (k l)).const_mul _),
      covariance_const_mul_right, hz, mul_zero, sub_zero]
    dsimp only [R]
    rw [covariance_fun_sub_left (hx i) ((hy (k i)).const_mul _) (hx l),
      covariance_const_mul_left]

end ELU
