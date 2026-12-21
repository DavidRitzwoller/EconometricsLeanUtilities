/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
import Mathlib.Tactic.Ring

/-!
# Adding independent noise to a Gaussian array
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix
namespace ELU

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A B : Matrix I I ℝ} {a : ℝ}

theorem gaussianArray_add_noise (D : Type*) [Fintype D] [DecidableEq D] (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hs : 0 ≤ a) :
    GaussianArray ((centeredArrayLaw D A).prod (centeredArrayLaw D B))
      (fun z ↦ z.1 + √a • z.2) (A + a • B) 1 := by
  let Ω := D → I → ℝ
  let μ := (centeredArrayLaw D A).prod (centeredArrayLaw D B)
  have := centeredArrayLaw_gaussian D ha
  have := centeredArrayLaw_gaussian D hb
  have hx := gaussianArray_of_preserving (D := D)
    (measurePreserving_fst (ν := centeredArrayLaw D B)) ha
  have hy := gaussianArray_of_preserving (D := D)
    (measurePreserving_snd (μ := centeredArrayLaw D A)) hb
  let X (j : D) (i : I) (z : Ω × Ω) := z.1 j i
  let Y (j : D) (i : I) (z : Ω × Ω) := z.2 j i
  have hX (j i) : MemLp (X j i) 2 μ := ((hx.joint.eval j).eval i).memLp_two
  have hY (j i) : MemLp (Y j i) 2 μ := ((hy.joint.eval j).eval i).memLp_two
  have hz (j l i k) : cov[X j i, Y l k; μ] = 0 := by
    have he (j : D) (i : I) : Measurable (fun x : D → I → ℝ ↦ x j i) := by fun_prop
    exact (indepFun_prod (he j i) (he l k)).covariance_eq_zero (hX j i) (hY l k)
  refine ⟨IsGaussian.hasGaussianLaw_id.map
    (ContinuousLinearMap.fst ℝ Ω Ω + √a • ContinuousLinearMap.snd ℝ Ω Ω), ?_, ?_⟩
  · intro j i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hX j i).integrable one_le_two)
      (((hY j i).const_mul _).integrable one_le_two), integral_const_mul,
      hx.mean, hy.mean, mul_zero, add_zero]
  · intro j l i k
    change cov[X j i + √a • Y j i, X l k + √a • Y l k; μ] = _
    rw [covariance_add_left (hX j i) ((hY j i).const_smul _)
        ((hX l k).add ((hY l k).const_smul _)),
      covariance_smul_left, covariance_add_right (hX j i) (hX l k) ((hY l k).const_smul _),
      covariance_add_right (hY j i) (hX l k) ((hY l k).const_smul _),
      covariance_smul_right, covariance_smul_right, covariance_comm (Y j i) (X l k),
      hz, hz, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hv : cov[X j i, X l k; μ] = A i k * (1 : Matrix D D ℝ) j l := hx.cov j l i k
    have hw : cov[Y j i, Y l k; μ] = B i k * (1 : Matrix D D ℝ) j l := hy.cov j l i k
    rw [hv, hw, mul_zero, add_zero, zero_add, ← mul_assoc (√a), mul_self_sqrt hs]
    ring

end ELU
