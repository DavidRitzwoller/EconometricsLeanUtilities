/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
public import ELU.Probability.Gaussian.Arrays.GaussianArrayParameter

/-!
# Gaussian columns with unrestricted location parameters
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {I D : Type*}

/-- Each column has its own mean shared across the rows. -/
def constantColumns (I : Type*) (m : D → ℝ) : D → I → ℝ := fun j _ ↦ m j

theorem measurable_constantColumns (I : Type*) :
    Measurable (constantColumns (D := D) I) := by
  unfold constantColumns
  fun_prop

variable [Fintype I] [DecidableEq I] [Fintype D] {A : Matrix I I ℝ}

noncomputable def shiftedArrayLaw (A : Matrix I I ℝ) (m : D → ℝ) : Measure (D → I → ℝ) :=
  (centeredArrayLaw D A).map fun y ↦ constantColumns I m + y

theorem shiftedArrayLaw_gaussian (ha : A.PosSemidef) (m : D → ℝ) :
    IsGaussian (shiftedArrayLaw A m) := by
  have := centeredArrayLaw_gaussian D ha
  unfold shiftedArrayLaw
  infer_instance

theorem shiftedArrayLaw_real (m : D → ℝ) {E : Set (D → I → ℝ)} (he : MeasurableSet E) :
    (shiftedArrayLaw A m).real E =
      (centeredArrayLaw D A).real ((fun y ↦ constantColumns I m + y) ⁻¹' E) := by
  rw [shiftedArrayLaw, measureReal_def, Measure.map_apply (by fun_prop) he]
  rfl

theorem shiftedArrayLaw_mean (ha : A.PosSemidef) (m : D → ℝ) (j : D) (i : I) :
    (∫ y, y j i ∂shiftedArrayLaw A m) = m j := by
  classical
  have := centeredArrayLaw_probability D A
  have h := gaussianArray_id D ha
  have hi := ((h.joint.eval j).eval i).memLp_two.integrable one_le_two
  have he : Measurable (fun y : D → I → ℝ ↦ y j i) := by fun_prop
  rw [shiftedArrayLaw, integral_map (by fun_prop) he.aestronglyMeasurable]
  change (∫ y, m j + id y j i ∂centeredArrayLaw D A) = _
  rw [integral_add (integrable_const _) hi, h.mean, integral_const, probReal_univ,
    one_smul, add_zero]

theorem shiftedArrayLaw_cov [DecidableEq D] (ha : A.PosSemidef) (m : D → ℝ)
    (j k : D) (i l : I) :
    cov[fun y ↦ y j i, fun y ↦ y k l; shiftedArrayLaw A m] = A i l * (1 : Matrix D D ℝ) j k := by
  have := centeredArrayLaw_probability D A
  have h := gaussianArray_id D ha
  have hi (a : D) (b : I) := ((h.joint.eval a).eval b).memLp_two.integrable one_le_two
  have he (a : D) (b : I) : Measurable (fun y : D → I → ℝ ↦ y a b) := by fun_prop
  rw [shiftedArrayLaw, covariance_map_fun (he j i).aestronglyMeasurable
    (he k l).aestronglyMeasurable (by fun_prop)]
  change cov[fun y : D → I → ℝ ↦ m j + id y j i, fun y : D → I → ℝ ↦ m k + id y k l;
    centeredArrayLaw D A] = _
  rw [covariance_const_add_left (hi j i), covariance_const_add_right (hi k l)]
  exact h.cov j k i l

theorem measurable_shiftedArrayLaw {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Matrix I I ℝ} {m : Ω → D → ℝ}
    (hb : ∀ i k, Measurable fun ω ↦ B ω i k) (hp : ∀ ω, (B ω).PosSemidef)
    (hm : Measurable m)
    {E : Set (D → I → ℝ)} (he : MeasurableSet E) :
    Measurable fun ω ↦ (shiftedArrayLaw (B ω) (m ω)).real E := by
  classical
  have hs := measurable_arraySample D hb hp
  have ht : Measurable (fun z : Ω × (D × I → ℝ) ↦
      constantColumns I (m z.1) + arraySample D (B z.1) z.2) :=
    ((measurable_constantColumns I).comp (hm.comp measurable_fst)).add hs
  have heq (ω : Ω) : (shiftedArrayLaw (B ω) (m ω)).real E =
      (diagonalNormal 1).real
        ((fun y ↦ constantColumns I (m ω) + arraySample D (B ω) y) ⁻¹' E) := by
    have h₁ : Measurable (arraySample D (B ω)) := measurable_arrayFactor D _
    have h₂ : Measurable (fun y ↦ constantColumns I (m ω) + y) := by fun_prop
    rw [shiftedArrayLaw_real _ he, centeredArrayLaw, measureReal_def,
      Measure.map_apply h₁ (h₂ he)]
    rfl
  simp_rw [heq]
  exact (measurable_measure_prodMk_left (ν := diagonalNormal 1) (ht he)).ennreal_toReal

end ELU
