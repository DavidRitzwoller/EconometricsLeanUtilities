/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayCharacteristic
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The characteristic function of a sum of Gaussian quadratic forms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] {μ : Measure Ω} {S : Matrix I I ℝ} {X : Ω → J → I → ℝ}

theorem charFun_one_map {Y : Ω → ℝ} (hy : AEMeasurable Y μ) :
    charFun (μ.map Y) 1 = ∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ := by
  rw [charFun_apply_real, integral_map hy (by fun_prop)]
  simp only [Complex.ofReal_one, one_mul, mul_comm Complex.I]

theorem GaussianArray.arrayPhi_eq (h : GaussianArray μ X S 1)
    (hs : S.PosSemidef) (A : J → Matrix I I ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((∑ j, quadraticValue (A j) (X ω j) : ℝ) : ℂ)) ∂μ) =
      arrayPhi A S := by
  have := h.joint.isProbabilityMeasure
  let Y := fun j ω ↦ quadraticValue (A j) (X ω j)
  have hi : iIndepFun (fun j ω ↦ X ω j) μ :=
    GaussianArray.indep_of_diagonal (v := fun _ ↦ 1) h
  have hm (j : J) : Measurable (fun z ↦ quadraticValue (A j) z) := by
    unfold quadraticValue
    fun_prop
  have hy (j : J) : AEMeasurable (Y j) μ :=
    (hm j).comp_aemeasurable (h.joint.eval j).aemeasurable
  have hx : iIndepFun Y μ := hi.comp (fun j z ↦ quadraticValue (A j) z) hm
  have hz : AEMeasurable (fun ω ↦ ∑ j, Y j ω) μ :=
    Finset.aemeasurable_fun_sum _ (fun j _ ↦ hy j)
  rw [← charFun_one_map hz, hx.charFun_map_fun_sum_eq_prod hy, Finset.prod_apply, arrayPhi]
  exact prod_congr rfl fun j _ ↦ (charFun_one_map (hy j)).trans
    ((h.column j (by simp)).quadraticPhi_eq hs (A j))

end ELU
