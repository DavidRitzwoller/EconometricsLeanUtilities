/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reflecting an unused row in a conditional Gaussian score
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open scoped Matrix
namespace ELU

variable {I D : Type*} {s : I → ℝ} {H : Matrix I I ℝ} {E : Set (D → I → ℝ)}

/-- Apply row signs simultaneously to all columns. -/
def signRows (s : I → ℝ) (x : D → I → ℝ) (d : D) (i : I) := s i * x d i

theorem measurable_signRows (s : I → ℝ) : Measurable (signRows (D := D) s) := by
  unfold signRows
  fun_prop

theorem RowSignInvariant.noise_preimage (he : RowSignInvariant E)
    (hs : ∀ i, s i ^ 2 = 1) (a : ℝ) (x : D → I → ℝ) :
    signRows s ⁻¹' noiseEvent a E (signRows s x) = noiseEvent a E x := by
  ext z
  have ht : signRows s x + √a • signRows s z = signRows s (x + √a • z) := by
    funext d i
    simp only [signRows, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [noiseEvent, Set.mem_preimage, ht]
  exact he s hs _

variable [DecidableEq I]

theorem signRows_identity (hs : ∀ i, s i ^ 2 = 1) (i j : I) :
    s i * (1 : Matrix I I ℝ) i j * s j = (1 : Matrix I I ℝ) i j := by
  by_cases h : i = j
  · subst j
    simp [← sq, hs]
  · simp [h]

variable [Fintype I] [Fintype D]

theorem signRows_preserving (D : Type*) [Fintype D] {A : Matrix I I ℝ} (ha : A.PosSemidef)
    (h : ∀ i j, s i * A i j * s j = A i j) :
    MeasurePreserving (signRows s) (centeredArrayLaw D A) (centeredArrayLaw D A) := by
  classical
  have hx := (gaussianArray_id D ha).rows (diagonal s)
  have hl : diagonal s * A * (diagonal s)ᵀ = A := by
    ext i j
    rw [diagonal_transpose, mul_diagonal, diagonal_mul, h]
  have he (x : D → I → ℝ) : mixRows (diagonal s) (id x) = signRows s x := by
    funext d i
    simp [signRows, mixRows, diagonal_apply]
  simp only [he, hl] at hx
  exact ⟨measurable_signRows _, hx.law ha⟩

theorem arrayScore_sign_neg (hs : ∀ i, s i ^ 2 = 1)
    (hh : ∀ i j, s i * H i j * s j = -H i j) (z : D → I → ℝ) :
    arrayScore H (signRows s z) = -arrayScore H z := by
  have hz (i : I) : H i i = 0 := by
    have hi := hh i i
    rw [mul_right_comm, ← sq, hs, one_mul] at hi
    linarith
  unfold arrayScore
  simp only [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    simp [hz]
  simp only [arrayScoreEntry, signRows, one_apply_ne h, sub_zero]
  linear_combination z d i * z d j / 2 * hh i j

theorem RowSignInvariant.smoothScore_neg (he : RowSignInvariant E)
    (hm : MeasurableSet E) (hs : ∀ i, s i ^ 2 = 1)
    (hh : ∀ i j, s i * H i j * s j = -H i j) (a : ℝ) (x : D → I → ℝ) :
    smoothScore a E H (signRows s x) = -smoothScore a E H x := by
  have ht := signRows_preserving D (A := 1) .one (signRows_identity hs)
  unfold smoothScore arrayScoreMean
  conv_lhs => rw [← ht.map_eq]
  rw [setIntegral_map (measurableSet_noiseEvent hm a _)
    (measurable_arrayScore H).aestronglyMeasurable ht.aemeasurable, he.noise_preimage hs]
  simp only [arrayScore_sign_neg hs hh, integral_neg]

end ELU
