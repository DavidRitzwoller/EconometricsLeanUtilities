/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Normalized pure powers and exponential tensors

Degree m uses ordered words of length m. Repeated letters and their
permutations are separate coordinates in the ambient Hilbert space.
The pure tensor itself is symmetric.
-/

@[expose] public section
open Real Matrix Finset
open scoped RealInnerProductSpace
namespace ELU

variable {I : Type*} [Fintype I]

/-- Hilbert tensor power in the orthonormal word basis. -/
abbrev WordSpace (I : Type*) [Fintype I] (m : ℕ) :=
  EuclideanSpace ℝ (Fin m → I)

/-- Tensor power divided by the square root of the factorial. -/
noncomputable def purePower (t : I → ℝ) (m : ℕ) : WordSpace I m :=
  WithLp.toLp 2 (fun w : Fin m → I ↦ (∏ i, t (w i)) / √(m.factorial : ℝ))

theorem purePower_inner (s t : I → ℝ) (m : ℕ) :
    ⟪purePower s m, purePower t m⟫ = (s ⬝ᵥ t) ^ m / m.factorial := by
  have hp : (∑ w : Fin m → I, ∏ i, s (w i) * t (w i)) = (s ⬝ᵥ t) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : I) ↦ s i * t i)]
    simp [dotProduct]
  rw [PiLp.inner_apply, ← hp, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [purePower, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Finset.prod_mul_distrib, mul_comm]

theorem purePower_neg (t : I → ℝ) (m : ℕ) :
    purePower (-t) m = (-1 : ℝ) ^ m • purePower t m := by
  ext w
  simp [purePower, Finset.prod_neg, mul_div_assoc]

/-- The Hilbert direct sum of the full tensor powers. -/
abbrev TensorSeries (I : Type*) [Fintype I] := lp (WordSpace I) 2

theorem hasSum_purePower_inner (s t : I → ℝ) :
    HasSum (fun m ↦ ⟪purePower s m, purePower t m⟫) (exp (s ⬝ᵥ t)) := by
  simp only [purePower_inner, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- Exponential vector with factorial normalization. -/
noncomputable def exponentialTensor (t : I → ℝ) : TensorSeries I :=
  ⟨purePower t, by
    rw [memℓp_gen_iff (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, real_inner_self_eq_norm_sq] using
      (hasSum_purePower_inner t t).summable⟩

theorem exponentialTensor_apply (t : I → ℝ) (m : ℕ) :
    exponentialTensor t m = purePower t m := rfl

theorem exponentialTensor_inner (s t : I → ℝ) :
    ⟪exponentialTensor s, exponentialTensor t⟫ = exp (s ⬝ᵥ t) :=
  (lp.hasSum_inner _ _).unique (hasSum_purePower_inner s t)

end ELU
