/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# The first variation of the determinant in arbitrary directions

The product expansion works at a singular matrix and exposes the
coefficient of each perturbation entry.
-/

@[expose] public section
open Finset Matrix
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Linear functional obtained by replacing one factor at a time. -/
noncomputable def detSlope (A : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℝ] ℂ where
  toFun H := ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i, (∏ j ∈ univ.erase i, A (σ j) j) * H (σ i) i
  map_add' X Y := by simp only [Matrix.add_apply, mul_add, sum_add_distrib]
  map_smul' a X := by
    simp only [RingHom.id_apply, Matrix.smul_apply, Complex.real_smul, mul_sum]
    refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun i _ ↦ ?_
    ring

theorem detSlope_apply (A H : Matrix I I ℂ) :
    detSlope A H = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ univ.erase i, A (σ j) j) * H (σ i) i := rfl

theorem hasDerivAt_det {A : ℝ → Matrix I I ℂ} {H : Matrix I I ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u ↦ A u i j) (H i j) t) :
    HasDerivAt (fun u ↦ (A u).det) (detSlope (A t) H) t := by
  simp only [det_apply', detSlope_apply]
  refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_finsetProd (f := fun i u ↦ A u (σ i) i)
    (f' := fun i ↦ H (σ i) i) fun i _ ↦ h _ _

theorem norm_perm_sign (σ : Equiv.Perm I) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end ELU
