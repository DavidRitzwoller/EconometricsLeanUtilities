/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordInsertion
import Mathlib.Tactic.Ring

/-!
# Finite changes of a tensor with one insertion
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J : Type*} {S T U V D : Matrix I J ℝ} {r e c : ℝ}

theorem wordInsertion_sub_succ (S T U V D : Matrix I J ℝ) (n : ℕ) :
    wordInsertion S T D (n + 1) - wordInsertion U V D (n + 1) =
      wordPrepend D (wordPower S (n + 1) - wordPower U (n + 1)) +
      wordPrepend (T - V) (wordInsertion S T D n) +
      wordPrepend V (wordInsertion S T D n - wordInsertion U V D n) := by
  simp only [wordInsertion]
  ext u v
  simp only [wordPrepend, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  ring

theorem wordInsertion_zero (S T U V D : Matrix I J ℝ) :
    wordInsertion S T D 0 = wordInsertion U V D 0 := by
  rw [wordInsertion, wordInsertion, show wordPower S 0 = wordPower U 0 by
    ext u v; simp [wordPower, wordMatrix]]

variable [Fintype I] [Fintype J]

/-- One marked slot and one changing slot leave m factors at the contraction bound. -/
theorem wordInsertion_difference (hr : 0 ≤ r) (hs : EuclideanBound S r)
    (ht : EuclideanBound T r) (hu : EuclideanBound U r) (hv : EuclideanBound V r)
    (he : 0 ≤ e) (hd : EuclideanBound D e) (hc : 0 ≤ c)
    (h1 : EuclideanBound (S - U) c) (h2 : EuclideanBound (T - V) c) (m : ℕ) :
    EuclideanBound (wordInsertion S T D (m + 1) - wordInsertion U V D (m + 1))
      ((m + 2 : ℝ) * (m + 1) * r ^ m * e * c) := by
  have hf (n : ℕ) := (hd.prepend (wordPower_change hr hs hu hc h1 n)).add
    (h2.prepend (wordInsertion_bound hr hs ht he hd n)) (by positivity) (by positivity)
  induction m with
  | zero =>
    rw [wordInsertion_sub_succ, wordInsertion_zero S T U V, sub_self,
      show wordPrepend V (0 : Matrix (Fin (0 + 1) → I) (Fin (0 + 1) → J) ℝ) = 0 by
        ext; simp [wordPrepend], add_zero]
    refine (hf 0).mono (by positivity) ?_
    norm_num
    exact le_of_eq (by ring)
  | succ m ih =>
    rw [wordInsertion_sub_succ]
    convert (hf (m + 1)).add (hv.prepend ih) (by positivity) (by positivity) using 1
    rw [Nat.cast_succ, pow_succ]
    ring

end ELU
