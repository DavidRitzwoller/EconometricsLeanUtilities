/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordInsertionChange
import Mathlib.Tactic.Ring

/-!
# Removing all terms with equal unmarked factors
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} [Fintype K] {S T D : Matrix I J ℝ} {U V : K → Matrix I J ℝ}
  {b c : K → ℝ} {r e : ℝ}

theorem insertion_interaction_eq (ht : T = ∑ k, V k) (S D : Matrix I J ℝ)
    (U : K → Matrix I J ℝ) (n : ℕ) :
    wordInsertion S T D (n + 1) - ∑ k, wordInsertion (U k) (V k) D (n + 1) =
      wordPrepend D (wordPower S (n + 1) - ∑ k, wordPower (U k) (n + 1)) +
      ∑ k, wordPrepend (V k) (wordInsertion S T D n - wordInsertion (U k) (V k) D n) := by
  simp only [wordInsertion, wordPrepend_sub, wordPrepend_sum_right, sum_add_distrib,
    sum_sub_distrib, ← wordPrepend_sum, ← ht]
  abel

theorem insertion_interaction_one (hs : S = ∑ k, U k) (ht : T = ∑ k, V k)
    (D : Matrix I J ℝ) :
    wordInsertion S T D 1 - ∑ k, wordInsertion (U k) (V k) D 1 = 0 := by
  have h0 (k : K) := wordInsertion_zero S T (U k) (V k) D
  have h1 : wordPower S 1 = ∑ k, wordPower (U k) 1 := by
    ext u v
    simp [wordPower, wordMatrix, hs, Matrix.sum_apply]
  rw [insertion_interaction_eq ht, h1, sub_self]
  have he (k : K) : wordInsertion S T D 0 - wordInsertion (U k) (V k) D 0 = 0 := by
    rw [h0 k, sub_self]
  simp only [he]
  ext u v
  simp [wordPrepend]

variable [Fintype I] [Fintype J]

/-- Bounds for a decomposition into components, each with a contractive power. -/
structure WordComponents (S : Matrix I J ℝ) (U : K → Matrix I J ℝ) (r : ℝ)
    (b c : K → ℝ) : Prop where
  whole : EuclideanBound S r
  sum : S = ∑ k, U k
  part : ∀ k, EuclideanBound (U k) r
  size : ∀ k, EuclideanBound (U k) (b k)
  rest : ∀ k, EuclideanBound (S - U k) (c k)

theorem insertion_interaction (hr : 0 ≤ r)
    (hs : WordComponents S U r b c) (ht : WordComponents T V r b c)
    (he : 0 ≤ e) (hd : EuclideanBound D e) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (m : ℕ) :
    EuclideanBound (wordInsertion S T D (m + 2) - ∑ k, wordInsertion (U k) (V k) D (m + 2))
      (((m : ℝ) + 3) * (m + 1) * r ^ m * e * ∑ k, b k * c k) := by
  rw [insertion_interaction_eq ht.sum]
  have h1 := hd.prepend (wordPower_interaction hr hs.whole hs.sum hs.part hb hs.size
    hc hs.rest m)
  have h2 (k : K) := (ht.size k).prepend
    (wordInsertion_difference hr hs.whole ht.whole (hs.part k) (ht.part k) he hd
      (hc k) (hs.rest k) (ht.rest k) m)
  have hp : 0 ≤ ∑ k, b k * c k := sum_nonneg fun k _ ↦ mul_nonneg (hb k) (hc k)
  have hn (k : K) : 0 ≤ b k * (((m : ℝ) + 2) * (m + 1) * r ^ m * e * c k) := by
    have := hb k
    have := hc k
    positivity
  convert h1.add (EuclideanBound.sum univ h2 hn) (by positivity) (sum_nonneg fun k _ ↦ hn k)
    using 1
  simp only [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

end ELU
