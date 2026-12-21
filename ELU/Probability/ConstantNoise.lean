/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.ShiftedArray
public import ELU.Probability.NoiseMoments
public import ELU.Probability.ResidualMatch

/-!
# Independent Gaussian means on the constant directions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {n : ℕ} {D I : Type*} [Fintype D] {a : ℝ}

theorem meanProjection_psd (n : ℕ) : (meanProjection n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (meanProjection_hermitian _) fun x ↦ ?_
  simp only [star_trivial, dotProduct, meanProjection_mulVec, ← Finset.sum_mul, sampleMean]
  rw [← mul_div_assoc, ← sq]
  positivity

/-- Variance a for each normalized constant coordinate corresponds
to variance a/n for each mean. -/
noncomputable def meanPrior (D : Type*) [Fintype D] (n : ℕ) (a : ℝ) :=
  diagonalNormal (fun _ : D ↦ a / n)

theorem meanPrior_probability (D : Type*) [Fintype D] (n : ℕ) (a : ℝ) :
    IsProbabilityMeasure (meanPrior D n a) := by
  unfold meanPrior
  infer_instance

theorem gaussianArray_constantColumns (D : Type*) [Fintype D] [DecidableEq D] (n : ℕ)
    (ha : 0 ≤ a) :
    GaussianArray (meanPrior D n a) (constantColumns (Fin n)) (a • meanProjection n)
      (1 : Matrix D D ℝ) := by
  let L : (D → ℝ) →L[ℝ] (D → Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj j
  have h := gaussianVector_diagonal (v := fun _ : D ↦ a / n) (fun _ ↦ by positivity)
  refine ⟨h.joint.map L, fun j _ ↦ h.mean j, fun j k i l ↦ ?_⟩
  refine (h.cov j k).trans ?_
  rw [diagonal_apply, Matrix.one_apply, Matrix.smul_apply, meanProjection, Matrix.of_apply,
    smul_eq_mul]
  split <;> ring

theorem meanPrior_law (D : Type*) [Fintype D] (n : ℕ) (ha : 0 ≤ a) :
    (meanPrior D n a).map (constantColumns (Fin n)) =
      centeredArrayLaw D (a • meanProjection n) := by
  classical
  exact (gaussianArray_constantColumns D n ha).law ((meanProjection_psd _).smul ha)

variable [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {E : Set (D → I → ℝ)}

theorem centeredArrayLaw_add_real (ha : A.PosSemidef) (hb : B.PosSemidef)
    (he : MeasurableSet E) :
    (centeredArrayLaw D (A + B)).real E =
      ∫ x, (centeredArrayLaw D B).real ((fun y ↦ x + y) ⁻¹' E) ∂centeredArrayLaw D A := by
  have heq : 1 + (B - 1) = B := by rw [add_comm, sub_add_cancel]
  have hp : (1 + (B - 1)).PosSemidef := heq.symm ▸ hb
  simpa only [smoothedEvent, noiseEvent, heq, one_smul, Real.sqrt_one] using
    (mean_smoothedEvent he ha hp zero_le_one).symm

theorem shiftedArrayLaw_integrated {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (ha : 0 ≤ a) {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    (∫ m, (shiftedArrayLaw A m).real E ∂meanPrior D n a) =
      (centeredArrayLaw D (A + a • meanProjection n)).real E := by
  have := centeredArrayLaw_probability D A
  have hm : Measurable (fun z : (D → Fin n → ℝ) × (D → Fin n → ℝ) ↦ z.1 + z.2) :=
    by fun_prop
  have ht : Measurable (fun x ↦ (centeredArrayLaw D A).real ((fun y ↦ x + y) ⁻¹' E)) :=
    (measurable_measure_prodMk_left (ν := centeredArrayLaw D A) (hm he)).ennreal_toReal
  rw [add_comm, centeredArrayLaw_add_real ((meanProjection_psd n).smul ha) hA he,
    ← meanPrior_law D n ha, integral_map (measurable_constantColumns _).aemeasurable
      ht.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun m ↦ shiftedArrayLaw_real m he)

end ELU
