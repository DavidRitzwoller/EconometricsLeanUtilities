/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable parameter dependence for Gaussian samples and Gram events
-/

@[expose] public section
open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I]
  {A : Ω → Matrix I I ℝ}

open scoped Classical in
/-- Continuity of the positive square root on its cone suffices even for
a merely measurable covariance and a singular law. -/
theorem measurable_covariance_root (hm : ∀ i k, Measurable fun ω ↦ A ω i k)
    (hp : ∀ ω, (A ω).PosSemidef) (i k : I) :
    Measurable fun ω ↦ CFC.sqrt (A ω) i k := by
  classical
  let S := {x : I → I → ℝ | (0 : Matrix I I ℝ) ≤ Matrix.of x}
  let g : Ω → S := fun ω ↦ ⟨fun i k ↦ A ω i k, (hp ω).nonneg⟩
  have hg : Measurable g :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr (hm i)).subtype_mk
  have hc : Continuous (fun x : S ↦ Matrix.of x.val) :=
    continuous_subtypeVal.matrixOf
  have hs := CFC.continuousOn_sqrt.comp_continuous hc (fun x ↦ x.property)
  exact (hs.matrix_elem i k).measurable.comp hg

variable [DecidableEq I]

theorem measurable_arraySample (J : Type*) (hm : ∀ i k, Measurable fun ω ↦ A ω i k)
    (hp : ∀ ω, (A ω).PosSemidef) :
    Measurable (fun z : Ω × (J × I → ℝ) ↦ arraySample J (A z.1) z.2) := by
  have hs := measurable_covariance_root hm hp
  unfold arraySample arrayFactor mixRows
  exact measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    Finset.measurable_fun_sum _ fun k _ ↦ ((hs i k).comp measurable_fst).mul
      ((measurable_pi_apply (j,k)).comp measurable_snd)

variable [Fintype J]

theorem measurable_centeredArrayLaw (hm : ∀ i k, Measurable fun ω ↦ A ω i k)
    (hp : ∀ ω, (A ω).PosSemidef) {s : Set (J → I → ℝ)} (hs : MeasurableSet s) :
    Measurable (fun ω ↦ (centeredArrayLaw J (A ω)).real s) := by
  have he (ω : Ω) : (centeredArrayLaw J (A ω)).real s =
      (diagonalNormal 1).real (arraySample J (A ω) ⁻¹' s) := by
    have hm' : Measurable (arraySample J (A ω)) := measurable_arrayFactor J _
    rw [centeredArrayLaw, measureReal_def, Measure.map_apply hm' hs]
    rfl
  simp_rw [he]
  exact (measurable_measure_prodMk_left (ν := diagonalNormal 1)
    (hs.preimage (measurable_arraySample J hm hp))).ennreal_toReal

theorem measurable_weightedGramCov (hm : ∀ i k, Measurable fun ω ↦ A ω i k)
    (hp : ∀ ω, (A ω).PosSemidef) (w : J → ℝ) (δ : ℝ) (i j k l : I) :
    Measurable (fun ω ↦ weightedGramCov w δ (A ω) i j k l) := by
  have hs := measurableSet_weightedGramEvent w δ i j
  have ht := measurableSet_weightedGramEvent w δ k l
  exact (measurable_centeredArrayLaw hm hp (hs.inter ht)).sub
    ((measurable_centeredArrayLaw hm hp hs).mul (measurable_centeredArrayLaw hm hp ht))

end ELU
