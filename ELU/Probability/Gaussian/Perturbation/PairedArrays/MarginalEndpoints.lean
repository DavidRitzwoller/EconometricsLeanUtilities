/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalScore
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CovarianceSplit

/-!
# Marginal changes in the original covariance units
-/

@[expose] public section
open MeasureTheory Matrix Real
namespace ELU

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
  {A A' B B' R : Matrix I I ℝ} {E F : Set (D → I → ℝ)} {a b c r L p : ℝ}

theorem SpectralLower.marginal_endpoints (hs : SpectralLower (pairedCov A B R) c)
    (ha : 0 < a) (hac : a < c) (hr : 0 ≤ r) (hb : EuclideanBound R r)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hz : 0 ≤ b)
    (hi : ∀ i j, |A' i j - A i j| ≤ b) (hj : ∀ i j, |B' i j - B i j| ≤ b)
    (ht : Fintype.card I * (b / a) ≤ 3 / 4)
    (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (he0 : (centeredArrayLaw D A).real E ≤ p)
    (he1 : (centeredArrayLaw D A').real E ≤ p)
    (hf0 : (centeredArrayLaw D B).real F ≤ p)
    (hf1 : (centeredArrayLaw D B').real F ≤ p) :
    let U := A - a • (1 : Matrix I I ℝ)
    let V := B - a • (1 : Matrix I I ℝ)
    let Δ := pairedEventCov A' B' R E F - pairedEventCov A B R E F
    let T := leftMarginalScore U V R a E F (noiseDirection a A A') +
      rightMarginalScore U V R a E F (noiseDirection a B B')
    let u := noiseSize (Fintype.card D) (Fintype.card I) (b / a) L
    |Δ| ≤ marginalChangeConstant (c - a) * r ^ 2 * u * p ∧
      |Δ - T| ≤ marginalRemainderConstant (c - a) * r ^ 2 * u ^ 2 * p := by
  have hu := (hs.split_margins a).marginal_variation (sub_pos.mpr hac) hr hb ha.le hm hn he hf
    (noiseDirection_hermitian hs.left.hermitian hh a)
    (noiseDirection_hermitian hs.right.hermitian hk a) (div_nonneg hz ha.le)
    (noiseDirection_entries ha hi) (noiseDirection_entries ha hj) rfl ht hl hp
    (by rw [sub_add_cancel]; exact he0) (by rw [noiseDirection_restore ha]; exact he1)
    (by rw [sub_add_cancel]; exact hf0) (by rw [noiseDirection_restore ha]; exact hf1)
  dsimp only at hu
  rw [noiseDirection_restore ha, noiseDirection_restore ha,
    sub_add_cancel, sub_add_cancel] at hu
  exact hu

theorem SpectralLower.marginal_change (hs : SpectralLower (pairedCov A B R) c)
    (ha : 0 < a) (hac : a < c) (hr : 0 ≤ r) (hb : EuclideanBound R r)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hz : 0 ≤ b)
    (hi : ∀ i j, |A' i j - A i j| ≤ b) (hj : ∀ i j, |B' i j - B i j| ≤ b)
    (ht : Fintype.card I * (b / a) ≤ 3 / 4) :
    |pairedEventCov A' B' R E F - pairedEventCov A B R E F| ≤
      marginalChangeConstant (c - a) * r ^ 2 *
        noiseSize (Fintype.card D) (Fintype.card I) (b / a) 1 := by
  have he' (S : Matrix I I ℝ) (U : Set (D → I → ℝ)) :
      (centeredArrayLaw D S).real U ≤ 1 := by
    have := centeredArrayLaw_probability D S
    exact measureReal_le_one
  exact (hs.marginal_endpoints ha hac hr hb hm hn he hf hh hk hz hi hj ht (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) (he' _ _) (he' _ _) (he' _ _) (he' _ _)).1.trans_eq
    (mul_one _)

end ELU
