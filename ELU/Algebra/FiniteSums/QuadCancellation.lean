/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cancellation of an unrestricted sum by a free index
-/

@[expose] public section
open Finset
namespace ELU

variable {I J : Type*} [Fintype I]

theorem quadAverage_sum (s : Finset J) (f : J → I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ ∑ t ∈ s, f t i j k l) = ∑ t ∈ s, quadAverage (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadAverage]
  | @insert a s ha ih =>
    simp only [sum_insert ha, quadAverage_add, ih]

theorem quadPart_sub (p : I → I → I → I → Prop) (f g : I → I → I → I → ℝ) :
    quadPart p (fun i j k l ↦ f i j k l - g i j k l) = quadPart p f - quadPart p g := by
  classical
  unfold quadPart
  rw [← quadAverage_sub]
  congr 1
  funext i j k l
  split <;> simp

theorem abs_quadPart_le {p : I → I → I → I → Prop} {f g : I → I → I → I → ℝ}
    (hg : ∀ i j k l, 0 ≤ g i j k l) (h : ∀ i j k l, p i j k l → |f i j k l| ≤ g i j k l) :
    |quadPart p f| ≤ quadAverage g := by
  classical
  refine abs_quadAverage_le fun i j k l ↦ ?_
  by_cases hp : p i j k l
  · rw [ite_eq_left hp]
    exact h i j k l hp
  · rw [ite_eq_right hp, abs_zero]
    exact hg i j k l

theorem quadAverage_free_last {v : I → ℝ} (hz : ∑ r, v r = 0) (f : I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ v i * v j * (v k * v l) * f i j k) = 0 := by
  have he (i j k l : I) : v i * v j * (v k * v l) * f i j k =
      v i * v j * v k * f i j k * v l := by ring
  simp only [quadAverage, he, ← Finset.mul_sum, hz, mul_zero, sum_const_zero, zero_div]

theorem quadAverage_free_right {v : I → ℝ} (hz : ∑ r, v r = 0) (p : Fin 2)
    (f : I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ v i * v j * (v k * v l) * f i j (![k,l] p)) = 0 := by
  fin_cases p
  · exact quadAverage_free_last hz f
  · rw [← quadAverage_swap_right]
    convert quadAverage_free_last hz f using 2
    funext i j k l
    change v i * v j * (v l * v k) * f i j k = _
    rw [mul_comm (v l)]

theorem quadAverage_free_left {v : I → ℝ} (hz : ∑ r, v r = 0) (p : Fin 2)
    (f : I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ v i * v j * (v k * v l) * f (![i,j] p) k l) = 0 := by
  rw [← quadAverage_swap_pairs]
  convert quadAverage_free_right hz p (fun i j k ↦ f k i j) using 2
  funext i j k l
  rw [mul_comm (v k * v l)]

end ELU
