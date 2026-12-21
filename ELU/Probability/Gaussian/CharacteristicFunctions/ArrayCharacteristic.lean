/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticCharacteristic
public import ELU.Analysis.Differentiation.InverseSquareSlope
public import ELU.Probability.Gaussian.CharacteristicFunctions.PencilSlopeBound
import Mathlib.Tactic.Ring

/-!
# Quadratic transforms for independent Gaussian columns
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {S T H : Matrix I I ℝ} {A : J → Matrix I I ℝ}

/-- Transform of the sum of columnwise quadratic forms. -/
noncomputable def arrayPhi (A : J → Matrix I I ℝ) (S : Matrix I I ℝ) :=
  ∏ j, quadraticPhi S (A j)

/-- Relative derivative with respect to the common covariance. -/
noncomputable def arraySlope (A : J → Matrix I I ℝ) (S : Matrix I I ℝ) :
    Matrix I I ℝ →ₗ[ℝ] ℂ :=
  (-1 / 2 : ℂ) • ∑ j, pencilSlope S (A j)

theorem arraySlope_apply (A : J → Matrix I I ℝ) (S H : Matrix I I ℝ) :
    arraySlope A S H = -(∑ j, pencilSlope S (A j) H) / 2 := by
  rw [arraySlope, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  ring

theorem arrayPhi_sq (hs : S.PosSemidef) (ha : ∀ j, (A j).IsHermitian) :
    arrayPhi A S ^ 2 * (∏ j, quadraticDet S (A j)) = 1 := by
  rw [arrayPhi, ← prod_pow, ← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ quadraticPhi_sq hs (ha j)

theorem arrayPhi_deriv (ha : ∀ j, (A j).IsHermitian)
    {s : Set ℝ} (hs : ∀ t ∈ s, (S + t • H).PosSemidef) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ arrayPhi A (S + u • H))
      (arraySlope A (S + t • H) H * arrayPhi A (S + t • H)) s t := by
  have hc : ContinuousOn (fun u ↦ arrayPhi A (S + u • H)) s :=
    continuousOn_finsetProd _ (fun j _ ↦ continuousOn_quadraticPhi
      (show ContinuousOn (fun v : ℝ ↦ S + v • H) s by fun_prop) hs (A j))
  have hd (j : J) := (quadraticDet_deriv S (A j) H t
    (norm_pos_iff.mp (zero_lt_one.trans_le
      (quadraticDet_lower (hs t ht) (ha j)).2))).hasDerivWithinAt (s := s)
  rw [arraySlope_apply]
  exact hasDerivWithinAt_inv_sq (hc t ht) ht (fun u hu ↦ arrayPhi_sq (hs u hu) ha)
    (hasDerivWithinAt_log_product univ (F := fun j v ↦ quadraticDet (S + v • H) (A j))
      (Z := fun j ↦ pencilSlope (S + t • H) (A j) H) hd)

theorem arrayPhi_fourth (hs : S.PosSemidef) (ha : ∀ j, (A j).IsHermitian) :
    ‖arrayPhi A S‖ ^ 4 * (∏ j, ‖quadraticDet S (A j)‖ ^ 2) = 1 := by
  have he := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (arrayPhi_sq hs ha)
  simpa only [norm_mul, norm_pow, norm_prod, mul_pow, ← pow_mul, ← prod_pow, norm_one,
    one_pow, show 2 * 2 = (4 : ℕ) from rfl] using he

end ELU
