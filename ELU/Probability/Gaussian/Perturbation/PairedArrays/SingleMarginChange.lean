/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleCrossScore
import Mathlib.Tactic.Ring

/-!
# A marginal expansion at fixed single-entry cross covariance
-/

@[expose] public section
open MeasureTheory Matrix Real
namespace ELU

theorem RowSignInvariant.even {I D : Type*} {E : Set (D → I → ℝ)}
    (he : RowSignInvariant E) (z : D → I → ℝ) : -z ∈ E ↔ z ∈ E := by
  have hh : (fun d k ↦ (-1 : ℝ) * z d k) = -z := by
    funext d k
    simp
  rw [← hh]
  exact he (fun _ ↦ -1) (by simp) z

variable {D : Type*} [Fintype D] {E F : Set (D → Fin 2 → ℝ)} {a b c x L p : ℝ}
  {A A' B B' : Matrix (Fin 2) (Fin 2) ℝ}

theorem single_margin_expansion (i j : Fin 2) (ha : 0 < a) (hc : a < c) (hx : c ≤ 1 - |x|)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hh : A.IsHermitian) (hk : B.IsHermitian) (hz : 0 ≤ b)
    (hi : ∀ k l, |A k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (hj : ∀ k l, |B k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (ht : 2 * (b / a) ≤ 3 / 4) (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (he0 : (centeredArrayLaw D 1).real E ≤ p) (he1 : (centeredArrayLaw D A).real E ≤ p)
    (hf0 : (centeredArrayLaw D 1).real F ≤ p) (hf1 : (centeredArrayLaw D B).real F ≤ p) :
    let R := Matrix.single i j x
    |pairedEventCov A B R E F - pairedEventCov 1 1 R E F -
      singleCrossScore a E F i j x (A - 1) (B - 1)| ≤
      marginalRemainderConstant (c - a) * x ^ 2 *
        noiseSize (Fintype.card D) 2 (b / a) L ^ 2 * p := by
  have hu := (((paired_single_lower i j x).mono hx).marginal_endpoints ha hc
    (abs_nonneg _) (single_euclideanBound i j x) hm hn he.even hf.even hh hk hz hi hj
    (by simpa using ht) hl hp he0 he1 hf0 hf1).2
  have hv := singleCrossScore_eq i j hc hx hm hn he hf hh hk
  simp only [sub_smul, one_smul] at hv
  rw [hv, sq_abs, Fintype.card_fin] at hu
  exact hu

/-- Compare two endpoints using a common expansion at the identity.
The same coefficients multiply the differences of the diagonal entries. -/
theorem single_margin_change (i j : Fin 2) (ha : 0 < a) (hc : a < c) (hx : c ≤ 1 - |x|)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hh : A.IsHermitian) (hk : B.IsHermitian) (hh' : A'.IsHermitian) (hk' : B'.IsHermitian)
    (hz : 0 ≤ b)
    (hi : ∀ k l, |A k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (hj : ∀ k l, |B k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (hi' : ∀ k l, |A' k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (hj' : ∀ k l, |B' k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (ht : 2 * (b / a) ≤ 3 / 4) (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (he0 : (centeredArrayLaw D 1).real E ≤ p) (he1 : (centeredArrayLaw D A).real E ≤ p)
    (hf0 : (centeredArrayLaw D 1).real F ≤ p) (hf1 : (centeredArrayLaw D B).real F ≤ p)
    (he2 : (centeredArrayLaw D A').real E ≤ p) (hf2 : (centeredArrayLaw D B').real F ≤ p) :
    let R := Matrix.single i j x
    |pairedEventCov A' B' R E F - pairedEventCov A B R E F -
      singleCrossScore a E F i j x (A' - A) (B' - B)| ≤
      2 * marginalRemainderConstant (c - a) * x ^ 2 *
        noiseSize (Fintype.card D) 2 (b / a) L ^ 2 * p := by
  have hu := single_margin_expansion i j ha hc hx hm hn he hf hh hk hz hi hj ht hl hp
    he0 he1 hf0 hf1
  have hv := single_margin_expansion i j ha hc hx hm hn he hf hh' hk' hz hi' hj' ht hl hp
    he0 he2 hf0 hf2
  have hw := (abs_sub _ _).trans (add_le_add hv hu)
  dsimp only
  rw [singleCrossScore_sub]
  simp only [singleCrossScore_sub] at hw
  convert hw using 1
  · congr 1
    abel
  · ring

end ELU
