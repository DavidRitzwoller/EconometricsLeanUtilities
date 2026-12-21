/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.MuirheadQuadratic.Statement
public import ELU.Probability.Gaussian.CharacteristicFunctions.SquareCharacteristic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# Diagonalization and the product of scalar transforms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

/-- Muirhead's product, in the centered case, including any zero weights. -/
theorem muirhead_quadraticTransform (Ω I : Type*) [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] : GaussianQuadraticTransform Ω I := by
  intro μ X M A h hm ha
  obtain ⟨L,w,hl,hd,-⟩ := covariance_diagonalization hm ha
  have hg := (gaussianVector_pi I).mulVec L
  rw [Matrix.mul_one, hl] at hg
  have hi := ((h.identDistrib hg).comp
    (u := fun x ↦ Complex.exp (Complex.I * (quadraticValue A x : ℂ)))
    (by unfold quadraticValue; fun_prop)).integral_eq
  let f (i : I) (x : ℝ) := Complex.exp (Complex.I * w i * (x : ℂ) ^ 2)
  have he (z : I → ℝ) :
      Complex.exp (Complex.I * (quadraticValue A (L *ᵥ z) : ℂ)) = ∏ i, f i (z i) := by
    rw [quadraticValue_mulVec, hd]
    have hd' : quadraticValue (diagonal w) z = ∑ i, w i * z i ^ 2 := by
      simp [quadraticValue, diagonal_apply, ite_mul, sq]
    rw [hd', Complex.ofReal_sum, mul_sum, Complex.exp_sum]
    exact prod_congr rfl fun i _ ↦ by simp [f, mul_assoc]
  simp only [Function.comp_def, id_eq, he] at hi
  rw [hi, integral_fintype_prod_eq_prod f, quadraticDet_eq_prod hl hd, ← prod_pow,
    ← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ gaussian_square_characteristic (w i)

end ELU
