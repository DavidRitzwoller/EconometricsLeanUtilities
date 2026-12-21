/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayLinear
public import ELU.Probability.Gaussian.Likelihood.VariancePath
import Mathlib.Tactic.Linarith

/-!
# Simultaneous diagonalization on a covariance segment from identity
-/

@[expose] public section
open Matrix MeasureTheory Real Finset Set
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {H L : Matrix I I ℝ} {p : I → ℝ} {r t : ℝ}

/-- Variances in the eigenbasis of the perturbation. -/
def spectralPath (J : Type*) (p : I → ℝ) (t : ℝ) (z : J × I) : ℝ :=
  1 + t * p z.2

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem spectralPath_zero (J : Type*) (p : I → ℝ) : spectralPath J p 0 = 1 := by
  ext z
  simp [spectralPath]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem hasDerivAt_spectralPath (p : I → ℝ) (t : ℝ) (z : J × I) :
    HasDerivAt (fun a ↦ spectralPath J p a z) (p z.2) t :=
  hasDerivAt_variancePath 1 _ _

theorem spectralPath_factor (hl : L * Lᵀ = 1) (hd : Lᵀ * H * L = diagonal p) (t : ℝ) :
    L * diagonal (fun i ↦ 1 + t * p i) * Lᵀ = 1 + t • H := by
  have hh : L * diagonal p * Lᵀ = H := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul,
      Matrix.mul_assoc, hl, Matrix.mul_one]
  rw [← diagonal_add, diagonal_one, show diagonal (fun i ↦ t * p i) = t • diagonal p
    from diagonal_smul t p, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hl,
    Matrix.mul_smul, Matrix.smul_mul, hh]

theorem spectralPath_psd (hl : L * Lᵀ = 1) (hd : Lᵀ * H * L = diagonal p)
    (hu : ∀ i, 0 ≤ 1 + t * p i) : (1 + t • H).PosSemidef := by
  rw [← spectralPath_factor hl hd, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosSemidef.diagonal (d := fun i ↦ 1 + t * p i) hu).mul_mul_conjTranspose_same _

theorem centeredArrayLaw_spectralPath (J : Type*) [Fintype J] (hl : L * Lᵀ = 1)
    (hd : Lᵀ * H * L = diagonal p) (hu : ∀ i, 0 ≤ 1 + t * p i) :
    centeredArrayLaw J (1 + t • H) =
      (diagonalNormal (spectralPath J p t)).map (arrayFactor J L) := by
  classical
  exact (gaussianArray_sample J (spectralPath_psd hl hd hu)).factor_law
    (u := fun i ↦ 1 + t * p i) hu (spectralPath_factor hl hd t)

theorem eventCov_spectralPath {E F : Set (J → I → ℝ)} (hm : MeasurableSet E)
    (hn : MeasurableSet F) (hl : L * Lᵀ = 1) (hd : Lᵀ * H * L = diagonal p)
    (hu : ∀ i, 0 ≤ 1 + t * p i) :
    eventCov (centeredArrayLaw J (1 + t • H)) E F =
      eventCov (diagonalNormal (spectralPath J p t))
        (arrayFactor J L ⁻¹' E) (arrayFactor J L ⁻¹' F) := by
  rw [centeredArrayLaw_spectralPath J hl hd hu,
    eventCov_map (measurable_arrayFactor J L).aemeasurable hm hn]

theorem eigenvalue_abs_le_frobenius (hh : H.IsHermitian) (i : I) :
    |hh.eigenvalues i| ≤ √(∑ j, ∑ k, H j k ^ 2) := by
  rw [← sum_eigenvalues_sq hh, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (hh.eigenvalues j)) (mem_univ i))

omit [Fintype I] [DecidableEq I] in
theorem spectralPath_speed (hp : ∀ i, |p i| ≤ r) (hr : r ≤ 3 / 4)
    (ht : t ∈ Icc (0 : ℝ) 1) (i : I) :
    0 < 1 + t * p i ∧ |p i / (1 + t * p i)| ≤ 4 * r := by
  have hx : |t * p i| ≤ r := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hp i)
  have hu : 1 / 4 ≤ 1 + t * p i := by linarith [(abs_le.mp hx).1]
  have hv : 0 < 1 + t * p i := by linarith
  rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact ⟨hv, (hp i).trans (by nlinarith [(abs_nonneg _).trans (hp i)])⟩

end ELU
