/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.InsertionBound
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.Parity

/-!
# Isolating entries by averaging signs
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J H K : Type*} [Fintype H] [Fintype K] [DecidableEq K]
  {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}

/-- Each column has entries in {−1,1}. Distinct columns are orthogonal. -/
structure OrthogonalSigns (σ : H → K → ℝ) : Prop where
  square : ∀ h k, σ h k ^ 2 = 1
  pair : ∀ k l, ∑ h, σ h k * σ h l = if k = l then (Fintype.card H : ℝ) else 0

omit [Fintype K] in
theorem OrthogonalSigns.odd_power (hs : OrthogonalSigns σ) {m : ℕ} (hm : Odd m)
    (h : H) (k : K) : σ h k ^ m = σ h k := by
  obtain ⟨a,rfl⟩ := hm
  rw [pow_succ, pow_mul, hs.square, one_pow, one_mul]

/-- With odd unmarked degree, the inserted factor must have the same label
as the common label of the other factors. -/
theorem OrthogonalSigns.insertion (hs : OrthogonalSigns σ)
    (hS : ∀ h, S h = ∑ k, σ h k • U k) (hT : ∀ h, T h = ∑ k, σ h k • V k)
    {m : ℕ} (hm : Odd m) (k : K) :
    (∑ h, wordInsertion (σ h k • U k) (σ h k • V k) (S h - T h) m) =
      ∑ _h : H, (wordPower (U k) (m + 1) - wordPower (V k) (m + 1)) := by
  have hD (h) : S h - T h = ∑ j, σ h j • (U j - V j) := by
    simp only [hS, hT, smul_sub, sum_sub_distrib]
  simp only [hD, wordInsertion_sum, wordInsertion_smul, hs.odd_power hm]
  rw [sum_comm]
  simp only [← Finset.sum_smul, hs.pair]
  simp [ite_smul, wordInsertion_change, Nat.cast_smul_eq_nsmul, smul_sub]

theorem OrthogonalSigns.sum_insertion (hs : OrthogonalSigns σ)
    (hS : ∀ h, S h = ∑ k, σ h k • U k) (hT : ∀ h, T h = ∑ k, σ h k • V k)
    {m : ℕ} (hm : Odd m) :
    (∑ h, (wordPower (S h) (m + 1) - wordPower (T h) (m + 1) -
      ∑ k, (wordPower (U k) (m + 1) - wordPower (V k) (m + 1)))) =
      ∑ h, (wordInsertion (S h) (T h) (S h - T h) m -
        ∑ k, wordInsertion (σ h k • U k) (σ h k • V k) (S h - T h) m) := by
  conv_lhs => rw [sum_sub_distrib]
  conv_rhs => rw [sum_sub_distrib]
  simp only [wordInsertion_change]
  congr 1
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ (hs.insertion hS hT hm k).symm

end ELU
