/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticDeterminant
public import ELU.Analysis.Differentiation.DeterminantBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The linear pencil in the Gaussian quadratic transform
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vary the covariance while keeping the coefficients fixed. -/
noncomputable def pencilPart (A : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℂ where
  toFun S := (-2 * Complex.I) • Complex.ofRealHom.mapMatrix (S * A)
  map_add' S T := by rw [Matrix.add_mul, map_add, smul_add]
  map_smul' a S := by
    rw [Matrix.smul_mul, RingHom.id_apply]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofRealHom_eq_coe, Complex.ofReal_mul]
    ring

noncomputable def quadraticPencil (S A : Matrix I I ℝ) : Matrix I I ℂ := 1 + pencilPart A S

theorem quadraticPencil_det (S A : Matrix I I ℝ) :
    (quadraticPencil S A).det = quadraticDet S A := by
  simp [quadraticPencil, pencilPart, quadraticDet, sub_eq_add_neg]

theorem quadraticPencil_sub (S T A : Matrix I I ℝ) :
    quadraticPencil S A - quadraticPencil T A = pencilPart A (S - T) := by
  rw [quadraticPencil, quadraticPencil, add_sub_add_left_eq_sub, map_sub]

/-- Relative derivative, without taking a complex logarithm. -/
noncomputable def pencilSlope (S A : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] ℂ :=
  (quadraticDet S A)⁻¹ • ((detSlope (quadraticPencil S A)).comp (pencilPart A))

theorem pencilSlope_apply (S A H : Matrix I I ℝ) :
    pencilSlope S A H = (quadraticDet S A)⁻¹ * detSlope (quadraticPencil S A) (pencilPart A H) :=
  rfl

theorem quadraticDet_deriv (S A H : Matrix I I ℝ) (t : ℝ)
    (hn : quadraticDet (S + t • H) A ≠ 0) :
    HasDerivAt (fun v ↦ quadraticDet (S + v • H) A)
      (pencilSlope (S + t • H) A H * quadraticDet (S + t • H) A) t := by
  rw [pencilSlope_apply, mul_comm (quadraticDet (S + t • H) A)⁻¹, inv_mul_cancel_right₀ hn]
  simp_rw [← quadraticPencil_det]
  refine hasDerivAt_det (A := fun v ↦ quadraticPencil (S + v • H) A) fun i j ↦ ?_
  simp only [quadraticPencil, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  simpa using ((((hasDerivAt_id' t).ofReal_comp.mul_const (pencilPart A H i j)).const_add
    (pencilPart A S i j)).const_add ((1 : Matrix I I ℂ) i j))

theorem pencilPart_bound {A H : Matrix I I ℝ} {p e : ℝ}
    (ha : ∀ i j, |A i j| ≤ p) (hh : ∀ i j, |H i j| ≤ e) (i j : I) :
    ‖pencilPart A H i j‖ ≤ 2 * Fintype.card I * p * e := by
  have hp := (abs_nonneg _).trans (ha i j)
  have h1 : |(H * A) i j| ≤ Fintype.card I * (p * e) := by
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hx (k : I) : |H i k * A k j| ≤ p * e := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (ha k j) (hh i k) (abs_nonneg _) hp
    simpa using sum_le_sum (s := univ) (fun k _ ↦ hx k)
  change ‖((-2 * Complex.I) • Complex.ofRealHom.mapMatrix (H * A)) i j‖ ≤ _
  simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num
  linarith

end ELU
