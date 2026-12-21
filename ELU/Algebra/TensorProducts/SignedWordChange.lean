/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.SignedInsertion

/-!
# Uniform comparison after subtracting changes on individual components
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype K] [DecidableEq K]
  {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
  {b c : K → ℝ} {r e : ℝ}

/-- A common decomposition for the two endpoints after each row sign change. -/
structure SignedComponents (σ : H → K → ℝ) (S T : H → Matrix I J ℝ)
    (U V : K → Matrix I J ℝ) (r e : ℝ) (b c : K → ℝ) : Prop where
  signs : OrthogonalSigns σ
  first : ∀ h, WordComponents (S h) (fun k ↦ σ h k • U k) r b c
  second : ∀ h, WordComponents (T h) (fun k ↦ σ h k • V k) r b c
  change : ∀ h, EuclideanBound (S h - T h) e
  lower : 0 ≤ r
  upper : r < 1
  size : 0 ≤ e
  weight : ∀ k, 0 ≤ b k
  other : ∀ k, 0 ≤ c k

noncomputable def signedChangeCost (H : Type*) [Fintype H] (r e : ℝ) (b c : K → ℝ) :=
  (Fintype.card H : ℝ) * (insertionConstant r * e * ∑ k, b k * c k)

theorem SignedComponents.nonneg (h : SignedComponents σ S T U V r e b c) :
    0 ≤ signedChangeCost H r e b c :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (insertionConstant_nonneg _) h.size)
    (sum_nonneg fun k _ ↦ mul_nonneg (h.weight k) (h.other k)))

theorem SignedComponents.words (h : SignedComponents σ S T U V r e b c)
    {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    EuclideanBound (∑ i, (wordPower (S i) m - wordPower (T i) m -
      ∑ k, (wordPower (U k) m - wordPower (V k) m))) (signedChangeCost H r e b c) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have ho : Odd n := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at he
    omega
  rw [h.signs.sum_insertion (fun i ↦ (h.first i).sum) (fun i ↦ (h.second i).sum) ho]
  have hb (i) := insertion_uniform h.lower h.upper (h.first i) (h.second i) h.size
    (h.change i) h.weight h.other (show 1 ≤ n by omega)
  have h0 : 0 ≤ insertionConstant r * e * ∑ k, b k * c k :=
    mul_nonneg (mul_nonneg (insertionConstant_nonneg _) h.size)
      (sum_nonneg fun k _ ↦ mul_nonneg (h.weight k) (h.other k))
  simpa only [sum_const, card_univ, nsmul_eq_mul, signedChangeCost] using
    EuclideanBound.sum univ hb (fun _ ↦ h0)

end ELU
