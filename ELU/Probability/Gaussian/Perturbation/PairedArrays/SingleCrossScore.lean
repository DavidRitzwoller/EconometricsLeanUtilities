/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreComponents
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalEndpoints
import Mathlib.Tactic.Ring

/-!
# Coefficients at identity margins with one active cross entry
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
namespace ELU

variable {D : Type*} [Fintype D] {E F : Set (D → Fin 2 → ℝ)}
  {a c x : ℝ} {i j : Fin 2}

/-- The weight on a left variance change, in the original covariance units. -/
noncomputable def singleLeftWeight (a : ℝ) (E F : Set (D → Fin 2 → ℝ))
    (i j : Fin 2) (x : ℝ) (k : Fin 2) : ℝ :=
  a⁻¹ * leftMarginalScore ((1 - a) • 1) ((1 - a) • 1) (Matrix.single i j x) a E F
    (Matrix.single k k 1)

/-- The weight on a right variance change, in the original covariance units. -/
noncomputable def singleRightWeight (a : ℝ) (E F : Set (D → Fin 2 → ℝ))
    (i j : Fin 2) (x : ℝ) (k : Fin 2) : ℝ :=
  a⁻¹ * rightMarginalScore ((1 - a) • 1) ((1 - a) • 1) (Matrix.single i j x) a E F
    (Matrix.single k k 1)

/-- The two diagonal sums at identity margins. -/
noncomputable def singleCrossScore (a : ℝ) (E F : Set (D → Fin 2 → ℝ))
    (i j : Fin 2) (x : ℝ) (H K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (∑ l, H l l * singleLeftWeight a E F i j x l) +
    ∑ l, K l l * singleRightWeight a E F i j x l

theorem singleCrossScore_sub (a : ℝ) (E F : Set (D → Fin 2 → ℝ)) (i j : Fin 2) (x : ℝ)
    (H H' K K' : Matrix (Fin 2) (Fin 2) ℝ) :
    singleCrossScore a E F i j x (H - H') (K - K') =
      singleCrossScore a E F i j x H K - singleCrossScore a E F i j x H' K' := by
  simp only [singleCrossScore, Matrix.sub_apply, sub_mul, sum_sub_distrib]
  abel

theorem single_cross_split (i j : Fin 2) (a : ℝ) (hx : c ≤ 1 - |x|) :
    SpectralLower (pairedCov ((1 - a) • 1) ((1 - a) • 1) (Matrix.single i j x)) (c - a) := by
  have ht := ((paired_single_lower i j x).mono hx).split_margins a
  simpa only [sub_smul, one_smul] using ht

theorem singleCrossScore_weights (i j : Fin 2) (ha : 0 < a) (hc : a < c) (hx : c ≤ 1 - |x|)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ z, -z ∈ E ↔ z ∈ E) (hf : ∀ z, -z ∈ F ↔ z ∈ F) (k : Fin 2) :
    let b := a⁻¹ * ((|x| / (c - a)) ^ 2 * noiseSize (Fintype.card D) 2 1 1)
    |singleLeftWeight a E F i j x k| ≤ b ∧ |singleRightWeight a E F i j x k| ≤ b := by
  have hs := single_cross_split i j a hx
  have hb := single_euclideanBound i j x
  have hl := hs.leftMarginalScore_bound (sub_pos.mpr hc) (abs_nonneg _) hb a hm hn hf
    (single_variance_hermitian k 1) zero_le_one (single_variance_unit k)
  have hr := hs.rightMarginalScore_bound (sub_pos.mpr hc) (abs_nonneg _) hb a hm hn he
    (single_variance_hermitian k 1) zero_le_one (single_variance_unit k)
  simp only [Fintype.card_fin] at hl hr
  simp only [singleLeftWeight, singleRightWeight, abs_mul, abs_of_pos (inv_pos.mpr ha)]
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity), mul_le_mul_of_nonneg_left hr
    (by positivity)⟩

theorem singleCrossScore_eq (i j : Fin 2) (hc : a < c) (hx : c ≤ 1 - |x|)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hh : A.IsHermitian) (hk : B.IsHermitian) :
    let U := (1 - a) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let R := Matrix.single i j x
    leftMarginalScore U U R a E F (noiseDirection a 1 A) +
      rightMarginalScore U U R a E F (noiseDirection a 1 B) =
      singleCrossScore a E F i j x (A - 1) (B - 1) := by
  have h := ((single_cross_split i j a hx).posDef (sub_pos.mpr hc)).posSemidef
  dsimp only
  rw [leftMarginalScore_components h a hm hn he (noiseDirection_hermitian isHermitian_one hh a),
    rightMarginalScore_components h a hm hn hf (noiseDirection_hermitian isHermitian_one hk a)]
  simp only [singleCrossScore, noiseDirection, Matrix.smul_apply, smul_eq_mul,
    singleLeftWeight, singleRightWeight, mul_assoc, mul_left_comm]

end ELU
