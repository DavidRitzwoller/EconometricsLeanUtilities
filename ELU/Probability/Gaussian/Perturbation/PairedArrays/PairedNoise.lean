/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedFunctional
public import ELU.Probability.Gaussian.Arrays.GaussianBlocks
public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseMoments

/-!
# Independent Gaussian noise in the two margins
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  {A H : Matrix I I ℝ} {B K : Matrix J J ℝ} {R : Matrix I J ℝ} {a : ℝ}

omit [Fintype I] [Fintype J] in
theorem paired_zero_posSemidef [Finite I] [Finite J] (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (pairedCov A B 0).PosSemidef := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (pairedCov_hermitian ha.isHermitian hb.isHermitian _) fun x ↦ ?_
  let u : I → ℝ := fun i ↦ x (.inl i)
  let v : J → ℝ := fun j ↦ x (.inr j)
  have hx : x = Sum.elim u v := by funext k; cases k <;> rfl
  rw [star_trivial, hx, pairedCov, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simpa only [star_trivial, transpose_zero, zero_mulVec, add_zero, zero_add] using!
    add_nonneg (ha.dotProduct_mulVec_nonneg u) (hb.dotProduct_mulVec_nonneg v)

omit [Fintype I] [Fintype J] in
theorem pairedCov_add_noise (A H : Matrix I I ℝ) (B K : Matrix J J ℝ) (R : Matrix I J ℝ)
    (a : ℝ) :
    pairedCov A B R + a • pairedCov H K 0 = pairedCov (A + a • H) (B + a • K) R := by
  ext (i|i) (j|j) <;> simp [pairedCov]

variable [DecidableEq I] [DecidableEq J]

theorem paired_zero_independent (D : Type*) [Fintype D] (ha : A.PosSemidef)
    (hb : B.PosSemidef) :
    IndepFun leftArray rightArray (centeredArrayLaw D (pairedCov A B 0)) := by
  classical
  have hx := gaussianArray_id D (paired_zero_posSemidef ha hb)
  have hi := hx.indep_rows Sum.inl Sum.inr (fun _ _ ↦ rfl)
  have hl : Measurable (fun (z : D × I → ℝ) d i ↦ z (d,i)) := by fun_prop
  have hr : Measurable (fun (z : D × J → ℝ) d j ↦ z (d,j)) := by fun_prop
  exact hi.comp hl hr

theorem paired_zero_probability (ha : A.PosSemidef) (hb : B.PosSemidef)
    {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}
    (he : MeasurableSet E) (hf : MeasurableSet F) :
    (centeredArrayLaw D (pairedCov A B 0)).real (leftArray ⁻¹' E ∩ rightArray ⁻¹' F) =
      (centeredArrayLaw D A).real E * (centeredArrayLaw D B).real F := by
  have ht := paired_zero_posSemidef ha hb
  rw [← (leftArray_law D ht).measureReal_preimage he.nullMeasurableSet,
    ← (rightArray_law D ht).measureReal_preimage hf.nullMeasurableSet]
  simp only [measureReal_def,
    (paired_zero_independent D ha hb).measure_inter_preimage_eq_mul E F he hf,
    ENNReal.toReal_mul]

theorem gaussianArray_paired_noise [DecidableEq D] (h : (pairedCov A B R).PosSemidef)
    (hh : H.PosSemidef) (hk : K.PosSemidef) (hs : 0 ≤ a) :
    GaussianArray ((centeredArrayLaw D (pairedCov A B R)).prod
      (centeredArrayLaw D (pairedCov H K 0)))
      (fun z ↦ z.1 + √a • z.2) (pairedCov (A + a • H) (B + a • K) R) 1 := by
  rw [← pairedCov_add_noise]
  exact gaussianArray_add_noise D h (paired_zero_posSemidef hh hk) hs

end ELU
