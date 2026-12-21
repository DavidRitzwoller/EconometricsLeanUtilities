/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalVariation
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedConvolution
import Mathlib.Tactic.Linarith

/-!
# First order expansion when both margins change

Split off an independent component of each margin. Holding the shared
array fixed leaves the Gaussian coupling unchanged. Its even-function
bound supplies the square of the cross norm in both estimates.
-/

@[expose] public section
open MeasureTheory Matrix Real
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]
  {A H : Matrix I I ℝ} {B K : Matrix J J ℝ} {R : Matrix I J ℝ}
  {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)} {c r a b L p : ℝ}

/-- Contribution of the left score to the first order approximation. -/
noncomputable def leftMarginalScore (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (a : ℝ) (E : Set (D → I → ℝ)) (F : Set (D → J → ℝ)) (H : Matrix I I ℝ) : ℝ :=
  pairedFunctional A B R (smoothScore a E H) (smoothedEvent a F 0)

/-- Contribution of the right score to the first order approximation. -/
noncomputable def rightMarginalScore (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (a : ℝ) (E : Set (D → I → ℝ)) (F : Set (D → J → ℝ)) (K : Matrix J J ℝ) : ℝ :=
  pairedFunctional A B R (smoothedEvent a E 0) (smoothScore a F K)

theorem SpectralLower.marginal_variation (hs : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (hr : 0 ≤ r) (hb : EuclideanBound R r) (ha : 0 ≤ a)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : H.IsHermitian) (hk : K.IsHermitian) (hz : 0 ≤ b)
    (hi : ∀ i j, |H i j| ≤ b) (hj : ∀ i j, |K i j| ≤ b)
    (hd : Fintype.card I = Fintype.card J) (ht : Fintype.card I * b ≤ 3 / 4)
    (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (he0 : (centeredArrayLaw D (A + a • (1 : Matrix I I ℝ))).real E ≤ p)
    (he1 : (centeredArrayLaw D (A + a • (1 + H))).real E ≤ p)
    (hf0 : (centeredArrayLaw D (B + a • (1 : Matrix J J ℝ))).real F ≤ p)
    (hf1 : (centeredArrayLaw D (B + a • (1 + K))).real F ≤ p) :
    let Δ := pairedEventCov (A + a • (1 + H)) (B + a • (1 + K)) R E F -
      pairedEventCov (A + a • (1 : Matrix I I ℝ)) (B + a • (1 : Matrix J J ℝ)) R E F
    let T := leftMarginalScore A B R a E F H + rightMarginalScore A B R a E F K
    let u := noiseSize (Fintype.card D) (Fintype.card I) b L
    |Δ| ≤ marginalChangeConstant c * r ^ 2 * u * p ∧
      |Δ - T| ≤ marginalRemainderConstant c * r ^ 2 * u ^ 2 * p := by
  have h := (hs.posDef hc).posSemidef
  have ht' : Fintype.card J * b ≤ 3 / 4 := by rwa [← hd]
  have hu := noiseVariation hm (hs.left.posDef hc).posSemidef ha hh hz hi ht hl hp he0 he1
  have hv := noiseVariation hn (hs.right.posDef hc).posSemidef ha hk hz hj ht' hl hp hf0 hf1
  rw [← hd] at hv
  have hH := ((spectralLower_identity_add hh hz hi).posDef (by linarith)).posSemidef
  have hK := ((spectralLower_identity_add hk hz hj).posDef (by linarith)).posSemidef
  have hi0 : ((1 : Matrix I I ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  have hj0 : ((1 : Matrix J J ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  have heq := pairedEventCov_smoothed h hi0 hj0 ha hm hn
  rw [add_zero, add_zero] at heq
  dsimp only
  rw [pairedEventCov_smoothed h hH hK ha hm hn, heq]
  exact hs.functional_variation hc hr hb ((exp_pos _).le.trans hp) hu hv
    (smoothedEvent_even hm he hi0 a) (smoothedEvent_even hn hf hj0 a)
    (smoothedEvent_even hn hf hK a)

end ELU
