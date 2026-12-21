/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower spectral bounds on covariance blocks and their perturbations
-/

@[expose] public section
open Matrix Finset Real
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {A A' : Matrix I I ℝ}
  {B : Matrix J J ℝ} {R : Matrix I J ℝ} {c c' e t b : ℝ}

/-- The real quadratic form lower bound, including symmetry. -/
structure SpectralLower (A : Matrix I I ℝ) (c : ℝ) : Prop where
  hermitian : A.IsHermitian
  bound : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j

theorem SpectralLower.posDef (ha : SpectralLower A c) (hc : 0 < c) : A.PosDef :=
  posDef_of_quadratic_lower ha.hermitian hc ha.bound

theorem SpectralLower.mono (ha : SpectralLower A c) (h : c' ≤ c) : SpectralLower A c' :=
  ⟨ha.hermitian, fun x ↦ (mul_le_mul_of_nonneg_right h
    (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (ha.bound x)⟩

theorem SpectralLower.principal (ha : SpectralLower A c) {f : J → I} (hf : Function.Injective f) :
    SpectralLower (A.submatrix f f) c :=
  ⟨ha.hermitian.submatrix _, principal_quadratic_lower ha.hermitian ha.bound hf⟩

theorem SpectralLower.left (h : SpectralLower (pairedCov A B R) c) : SpectralLower A c :=
  h.principal (f := Sum.inl) Sum.inl_injective

theorem SpectralLower.right (h : SpectralLower (pairedCov A B R) c) : SpectralLower B c :=
  h.principal (f := Sum.inr) Sum.inr_injective

theorem SpectralLower.perturb (ha : SpectralLower A c) (ha' : A'.IsHermitian)
    (he : 0 ≤ e) (hd : ∀ i j, |A' i j - A i j| ≤ e)
    (hc : c' ≤ c - Fintype.card I * e) : SpectralLower A' c' :=
  (show SpectralLower A' (c - Fintype.card I * e) from
    ⟨ha', quadratic_lower_perturbation ha.bound he hd⟩).mono hc

theorem SpectralLower.whitening [DecidableEq I] (ha : SpectralLower A c) (hc : 0 < c) :
    Nonempty (Whitening A c) := whitening_exists (ha.posDef hc) hc ha.bound

theorem SpectralLower.enlarge_cross (h : SpectralLower (pairedCov A B R) c)
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hr : ∀ i j, |R i j| ≤ b)
    (hc : Fintype.card (I ⊕ J) * ((t - 1) * b) < c) :
    (pairedCov A B (t • R)).PosSemidef := by
  have hd (i : I) (j : J) : |t * R i j - R i j| ≤ (t - 1) * b := by
    rw [← sub_one_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
    exact mul_le_mul_of_nonneg_left (hr i j) (sub_nonneg.mpr ht)
  have he := mul_nonneg (sub_nonneg.mpr ht) hb
  refine ((h.perturb (pairedCov_hermitian h.left.hermitian h.right.hermitian (t • R)) he ?_
    le_rfl).posDef (sub_pos.mpr hc)).posSemidef
  rintro (i|i) (j|j)
  · simpa using he
  · exact hd i j
  · exact hd j i
  · simpa using he

end ELU
