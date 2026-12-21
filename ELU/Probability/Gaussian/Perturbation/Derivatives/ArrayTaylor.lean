/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.ArraySpectralPath
import Mathlib.Tactic.Linarith

/-!
# Derivative and remainder for Gaussian row events at identity

Use one eigenbasis along the entire path. The probability of the
first event controls both the joint event and the product term.
-/

@[expose] public section
open MeasureTheory Real Matrix Finset Set Filter
open scoped Matrix Topology
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {H K : Matrix I I ℝ} {R q r : ℝ} {E F : Set (J → I → ℝ)}

theorem hasDerivAt_arrayCov (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hh : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ eventCov (centeredArrayLaw J (1 + t • H)) E F)
      (∑ i, H i i * arrayCovWeight E F i) 0 := by
  obtain ⟨U,hu,hd⟩ := exists_orthogonal_diagonalization hh
  let L := Uᵀ
  have hl : L * Lᵀ = 1 := by simpa [L] using hu
  have hd' : Lᵀ * H * L = diagonal hh.eigenvalues := by simpa [L] using hd
  have h0 (z : J × I) : 0 < spectralPath J hh.eigenvalues 0 z := by simp [spectralPath]
  have h := hasDerivAt_diagonalCov h0 (hasDerivAt_spectralPath hh.eigenvalues)
    (measurable_arrayFactor J L hm) (measurable_arrayFactor J L hn)
  rw [spectralPath_zero, arrayCovWeight_rotate he hf hm hn hl hd'] at h
  refine h.congr_of_eventuallyEq ?_
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < 1 + t * hh.eigenvalues i := by
    refine eventually_all.mpr fun i ↦ ?_
    exact (hasDerivAt_variancePath 1 (hh.eigenvalues i) 0).continuousAt.eventually
      (lt_mem_nhds (show 0 < variancePath 1 (hh.eigenvalues i) 0 by simp [variancePath]))
  filter_upwards [hs] with t ht
  exact eventCov_spectralPath hm hn hl hd' (fun i ↦ (ht i).le)

theorem arrayCov_remainder (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hh : H.IsHermitian)
    (hr : 0 ≤ r) (hr' : r ≤ 3 / 4) (hp : ∀ i, |hh.eigenvalues i| ≤ r)
    (hR : 1 ≤ R) (hq : exp (-R) ≤ q)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t • H).PosSemidef →
      (centeredArrayLaw J (1 + t • H)).real E ≤ q) :
    |eventCov (centeredArrayLaw J (1 + H)) E F - eventCov (centeredArrayLaw J 1) E F -
      ∑ i, H i i * arrayCovWeight E F i| ≤
        374 * (4 * r) ^ 2 * quadraticLevel (Fintype.card (J × I)) R ^ 2 * q := by
  obtain ⟨U,hu,hd⟩ := exists_orthogonal_diagonalization hh
  let L := Uᵀ
  have hl : L * Lᵀ = 1 := by simpa [L] using hu
  have hd' : Lᵀ * H * L = diagonal hh.eigenvalues := by simpa [L] using hd
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i) : 0 ≤ 1 + t * hh.eigenvalues i :=
    (spectralPath_speed hp hr' ht i).1.le
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
      diagonalProb (arrayFactor J L ⁻¹' E) (spectralPath J hh.eigenvalues t) ≤ q := by
    have hhq := hs t h (spectralPath_psd hl hd' (hx t h))
    rw [centeredArrayLaw_spectralPath J hl hd' (hx t h), measureReal_def,
      Measure.map_apply (measurable_arrayFactor J L) hm] at hhq
    exact hhq
  have h := diagonalCov_remainder (measurable_arrayFactor J L hm) (measurable_arrayFactor J L hn)
    (U := spectralPath J hh.eigenvalues) (p := fun z ↦ hh.eigenvalues z.2)
    (fun _ h z ↦ (spectralPath_speed hp hr' h z.2).1) (hasDerivAt_spectralPath _)
    (mul_nonneg (by norm_num) hr) (fun _ h z ↦ (spectralPath_speed hp hr' h z.2).2) hR hq ht
  rw [← eventCov_spectralPath hm hn hl hd' (hx 1 (right_mem_Icc.mpr zero_le_one)),
    ← eventCov_spectralPath hm hn hl hd' (hx 0 (left_mem_Icc.mpr zero_le_one)),
    spectralPath_zero, arrayCovWeight_rotate he hf hm hn hl hd', one_smul, zero_smul,
    add_zero] at h
  exact h

theorem arrayCov_entry_remainder (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hk : K.IsHermitian)
    (hr : 0 ≤ r) (hr' : Fintype.card I * r ≤ 3 / 4)
    (hp : ∀ i j, |K i j - (1 : Matrix I I ℝ) i j| ≤ r)
    (hR : 1 ≤ R) (hq : exp (-R) ≤ q)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t • (K - 1)).PosSemidef →
      (centeredArrayLaw J (1 + t • (K - 1))).real E ≤ q) :
    |eventCov (centeredArrayLaw J K) E F - eventCov (centeredArrayLaw J 1) E F -
      ∑ i, (K i i - 1) * arrayCovWeight E F i| ≤
        374 * (4 * (Fintype.card I * r)) ^ 2 * quadraticLevel (Fintype.card (J × I)) R ^ 2 *
          q := by
  have hh := hk.sub (isHermitian_one (n := I) (α := ℝ))
  have h := arrayCov_remainder he hf hm hn hh (by positivity) hr'
    (fun i ↦ (eigenvalue_abs_le_frobenius hh i).trans (frobenius_of_entry_bound hr hp)) hR hq hs
  rw [show 1 + (K - 1) = K by rw [add_comm, sub_add_cancel]] at h
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using h

end ELU
