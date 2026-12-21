/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedFunctional
public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseVariation

/-!
# Exact differences of Gaussian functional covariances
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ}
  {f f' h : (D → I → ℝ) → ℝ} {g g' k : (D → J → ℝ) → ℝ}
  {a b d u v p : ℝ}

theorem pairedFunctional_sub_left (hs : (pairedCov A B R).PosSemidef)
    (hf : SecondBound (centeredArrayLaw D A) f a)
    (hh : SecondBound (centeredArrayLaw D A) h d)
    (hg : SecondBound (centeredArrayLaw D B) g b) :
    pairedFunctional A B R (fun x ↦ f x - h x) g =
      pairedFunctional A B R f g - pairedFunctional A B R h g := by
  have := centeredArrayLaw_probability D (pairedCov A B R)
  exact covariance_sub_left (hf.pullback (leftArray_law D hs)).mem
    (hh.pullback (leftArray_law D hs)).mem (hg.pullback (rightArray_law D hs)).mem

theorem pairedFunctional_sub_right (hs : (pairedCov A B R).PosSemidef)
    (hf : SecondBound (centeredArrayLaw D A) f a)
    (hg : SecondBound (centeredArrayLaw D B) g b)
    (hk : SecondBound (centeredArrayLaw D B) k d) :
    pairedFunctional A B R f (fun y ↦ g y - k y) =
      pairedFunctional A B R f g - pairedFunctional A B R f k := by
  have := centeredArrayLaw_probability D (pairedCov A B R)
  exact covariance_sub_right (hf.pullback (leftArray_law D hs)).mem
    (hg.pullback (rightArray_law D hs)).mem (hk.pullback (rightArray_law D hs)).mem

theorem pairedFunctional_difference (hs : (pairedCov A B R).PosSemidef)
    (hl : NoiseVariation (centeredArrayLaw D A) f f' h u p)
    (hr : NoiseVariation (centeredArrayLaw D B) g g' k v p) :
    pairedFunctional A B R f' g' - pairedFunctional A B R f g =
      pairedFunctional A B R (fun x ↦ f' x - f x) g' +
      pairedFunctional A B R f (fun y ↦ g' y - g y) := by
  rw [pairedFunctional_sub_left hs hl.final hl.initial hr.final,
    pairedFunctional_sub_right hs hl.initial hr.final hr.initial]
  abel

theorem pairedFunctional_remainder (hs : (pairedCov A B R).PosSemidef)
    (hl : NoiseVariation (centeredArrayLaw D A) f f' h u p)
    (hr : NoiseVariation (centeredArrayLaw D B) g g' k v p) :
    pairedFunctional A B R f' g' - pairedFunctional A B R f g -
      (pairedFunctional A B R h g + pairedFunctional A B R f k) =
      pairedFunctional A B R (fun x ↦ f' x - f x - h x) g +
      pairedFunctional A B R f (fun y ↦ g' y - g y - k y) +
      pairedFunctional A B R (fun x ↦ f' x - f x) (fun y ↦ g' y - g y) := by
  rw [pairedFunctional_sub_left hs hl.change hl.score hr.initial,
    pairedFunctional_sub_right hs hl.initial hr.change hr.score,
    pairedFunctional_sub_left hs hl.final hl.initial hr.change,
    pairedFunctional_sub_left hs hl.final hl.initial hr.initial,
    pairedFunctional_sub_right hs hl.initial hr.final hr.initial,
    pairedFunctional_sub_right hs hl.final hr.final hr.initial]
  abel

end ELU
