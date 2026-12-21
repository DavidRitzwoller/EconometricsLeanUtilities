/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEndpoints
public import ELU.Algebra.Matrices.ArraySpectralPath
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint estimates for arbitrary fixed events on Gaussian arrays

The starting covariance is identity. The translated sets used for
conditional probabilities need no symmetry and may have zero mass.
-/

@[expose] public section
open Matrix MeasureTheory Set Real Finset
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {H : Matrix I I ℝ} {r R : ℝ} {E : Set (J → I → ℝ)}

theorem arrayScoreMean_bound (hm : MeasurableSet E) (hh : H.IsHermitian)
    (hr : 0 ≤ r) (hp : ∀ i, |hh.eigenvalues i| ≤ r) (hR : 1 ≤ R) :
    |arrayScoreMean E H| ≤ 4 * r * quadraticLevel (Fintype.card (J × I)) R *
      ((centeredArrayLaw J 1).real E + exp (-R)) := by
  obtain ⟨U,hu,hd⟩ := exists_orthogonal_diagonalization hh
  let L := Uᵀ
  have hl : L * Lᵀ = 1 := by simpa [L] using hu
  have hd' : Lᵀ * H * L = diagonal hh.eigenvalues := by simpa [L] using hd
  rw [arrayScoreMean_rotate hm hl hd', centeredArrayLaw_orthogonal J hl, measureReal_def,
    Measure.map_apply (measurable_arrayFactor J L) hm]
  exact diagonalMean_bound _ (fun _ ↦ one_pos) hr (fun z ↦ by
    rw [Pi.one_apply, div_one]
    exact hp z.2) hR

theorem arrayProb_endpoints (hm : MeasurableSet E) (hh : H.IsHermitian)
    (hr : 0 ≤ r) (hr' : r ≤ 3 / 4) (hp : ∀ i, |hh.eigenvalues i| ≤ r) (hR : 1 ≤ R) :
    let a := 4 * (4 * r) * quadraticLevel (Fintype.card (J × I)) R
    let z := (centeredArrayLaw J (1 : Matrix I I ℝ)).real E
    let w := (centeredArrayLaw J (1 + H)).real E
    |w - z| ≤ exp 1 * a * (z + w + 2 * exp (-R)) ∧
    |w - z - arrayScoreMean E H| ≤ 3 * exp 1 * a ^ 2 * (z + w + 2 * exp (-R)) := by
  obtain ⟨U,hu,hd⟩ := exists_orthogonal_diagonalization hh
  let L := Uᵀ
  have hl : L * Lᵀ = 1 := by simpa [L] using hu
  have hd' : Lᵀ * H * L = diagonal hh.eigenvalues := by simpa [L] using hd
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      diagonalProb (arrayFactor J L ⁻¹' E) (spectralPath J hh.eigenvalues t) =
        (centeredArrayLaw J (1 + t • H)).real E := by
    rw [centeredArrayLaw_spectralPath J hl hd'
      (fun i ↦ (spectralPath_speed hp hr' ht i).1.le), measureReal_def,
      Measure.map_apply (measurable_arrayFactor J L) hm]
    rfl
  have ht := diagonalProb_endpoints (measurable_arrayFactor J L hm)
    (U := spectralPath J hh.eigenvalues) (p := fun z ↦ hh.eigenvalues z.2)
    (fun _ h z ↦ (spectralPath_speed hp hr' h z.2).1)
    (hasDerivAt_spectralPath _) (mul_nonneg (by norm_num) hr)
    (fun _ h z ↦ (spectralPath_speed hp hr' h z.2).2) hR
  dsimp only at ht
  rw [he 1 (right_mem_Icc.mpr zero_le_one), he 0 (left_mem_Icc.mpr zero_le_one),
    one_smul, zero_smul, add_zero, spectralPath_zero, ← arrayScoreMean_rotate hm hl hd'] at ht
  exact ht

theorem eigenvalue_abs_of_entry (hh : H.IsHermitian) (hr : 0 ≤ r) (he : ∀ i j, |H i j| ≤ r)
    (i : I) : |hh.eigenvalues i| ≤ Fintype.card I * r := by
  have ht := frobenius_of_entry_bound (B := H) (A := 0) hr (fun i j ↦ by simpa using he i j)
  rw [sub_zero] at ht
  exact (eigenvalue_abs_le_frobenius hh i).trans ht

theorem spectralLower_identity_add (hh : H.IsHermitian) (hr : 0 ≤ r)
    (he : ∀ i j, |H i j| ≤ r) :
    SpectralLower (1 + H) (1 - Fintype.card I * r) := by
  apply (spectralLower_identity I).perturb (isHermitian_one.add hh) hr _ le_rfl
  intro i j
  rw [Matrix.add_apply, add_sub_cancel_left]
  exact he i j

end ELU
