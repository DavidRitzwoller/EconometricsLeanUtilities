/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-two U-statistics
Use ordered distinct pairs. For a symmetric kernel the average counts
each unordered observation pair twice with the corresponding normalization.
-/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory

namespace ELU
variable {n : ℕ} {E Ω : Type*} [MeasurableSpace Ω]

/-- Ordered-pair average, used for n ≥ 2. -/
noncomputable def uStatisticTwo (f : E × E → ℝ) (x : Fin n → E) : ℝ :=
  (∑ p ∈ (univ : Finset (Fin n)).offDiag, f (x p.1, x p.2)) / (n * ((n : ℝ) - 1))

/-- Centered first projection under the common marginal law. -/
noncomputable def hoeffdingFirst [MeasurableSpace E] (ν : Measure E) (f : E × E → ℝ)
    (x : E) : ℝ := (∫ y, f (x, y) ∂ν) - ∫ z, f z ∂ν.prod ν

/-- Remainder after removing the mean and both first projections. -/
noncomputable def hoeffdingSecond [MeasurableSpace E] (ν : Measure E) (f : E × E → ℝ)
    (z : E × E) : ℝ :=
  f z - (∫ w, f w ∂ν.prod ν) - hoeffdingFirst ν f z.1 - hoeffdingFirst ν f z.2

theorem offDiag_sum_endpoints (g : Fin n → ℝ) :
    (∑ p ∈ (univ : Finset (Fin n)).offDiag, (g p.1 + g p.2)) =
      2 * ((n : ℝ) - 1) * ∑ i, g i := by
  have hd : (univ : Finset (Fin n)).offDiag =
      (univ ×ˢ univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
    ext p
    simp [mem_offDiag]
  rw [hd, sum_filter, sum_product]
  have row (i : Fin n) : (∑ j : Fin n, if i ≠ j then g i + g j else 0) =
      (n : ℝ) * g i + (∑ j, g j) - (g i + g i) := by
    simp_rw [show ∀ j, (if i ≠ j then g i + g j else 0) =
        g i + g j - (if i = j then g i + g i else 0) from fun j ↦ by
          by_cases h : i = j <;> simp [h]]
    simp [sum_sub_distrib, sum_add_distrib]
  simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem offDiag_real_card (hn : 2 ≤ n) :
    (((univ : Finset (Fin n)).offDiag.card : ℕ) : ℝ) = n * ((n : ℝ) - 1) := by
  rw [offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (by nlinarith), Nat.cast_mul]
  ring

/-- Order-two Hoeffding identity. For a symmetric integrable kernel these are
the two canonical projections. This finite algebra requires no law for x. -/
theorem hoeffding_order_two [MeasurableSpace E] (hn : 2 ≤ n) (ν : Measure E)
    (f : E × E → ℝ) (x : Fin n → E) :
    uStatisticTwo f x - (∫ z, f z ∂ν.prod ν) =
      2 / n * (∑ i, hoeffdingFirst ν f (x i)) + uStatisticTwo (hoeffdingSecond ν f) x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nz : (n : ℝ) ≠ 0 := by linarith
  have no : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold uStatisticTwo hoeffdingSecond
  simp only [sub_sub, sum_sub_distrib, sum_const, nsmul_eq_mul, offDiag_real_card hn,
    sum_add_distrib]
  have h := offDiag_sum_endpoints (fun i ↦ hoeffdingFirst ν f (x i))
  rw [sum_add_distrib] at h
  field_simp
  linarith

/-- The canonical second projection integrates to zero in the second
coordinate for almost every first observation. Symmetry gives the other side. -/
theorem hoeffding_second_degenerate [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (f : E × E → ℝ) (hf : Integrable f (ν.prod ν)) :
    ∀ᵐ x ∂ν, (∫ y, hoeffdingSecond ν f (x, y) ∂ν) = 0 := by
  have hi : Integrable (hoeffdingFirst ν f) ν :=
    hf.integral_prod_left.sub (integrable_const _)
  have hz : (∫ y, hoeffdingFirst ν f y ∂ν) = 0 := by
    unfold hoeffdingFirst
    rw [integral_sub hf.integral_prod_left (integrable_const _), ← integral_prod f hf]
    simp
  filter_upwards [hf.prod_right_ae] with x hx
  simp only [hoeffdingSecond]
  have h1 : Integrable (fun y ↦ f (x,y) - ∫ w, f w ∂ν.prod ν) ν :=
    hx.sub (integrable_const _)
  have h2 : Integrable (fun y ↦ f (x,y) - (∫ w, f w ∂ν.prod ν) - hoeffdingFirst ν f x) ν :=
    h1.sub (integrable_const _)
  rw [integral_sub h2 hi, integral_sub h1 (integrable_const _),
    integral_sub hx (integrable_const _), hz]
  simp [hoeffdingFirst]

/-- Covariance row of an ordered pair. There are two copies of the same
unordered pair and four orientations per remaining observation. -/
theorem ordered_pair_covariance_sum (μ : Measure Ω) (Y : Fin n → Fin n → Ω → ℝ)
    (v c : ℝ) (hs : ∀ i j, Y i j = Y j i)
    (hv : ∀ i j, i ≠ j → covariance (Y i j) (Y i j) μ = v)
    (hc : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → covariance (Y i j) (Y i k) μ = c)
    (hd : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      covariance (Y i j) (Y k l) μ = 0)
    (i j : Fin n) (hij : i ≠ j) :
    (∑ p ∈ (univ : Finset (Fin n)).offDiag, covariance (Y i j) (Y p.1 p.2) μ) =
      2 * v + 4 * ((n : ℝ) - 2) * c := by
  let g := fun k ↦ (if k = i then c else 0) + (if k = j then c else 0)
  have row (p : Fin n × Fin n) (hp : p ∈ (univ : Finset (Fin n)).offDiag) :
      covariance (Y i j) (Y p.1 p.2) μ = (g p.1 + g p.2) +
        (if p = (i,j) then v - 2*c else 0) + (if p = (j,i) then v - 2*c else 0) := by
    obtain ⟨k,l⟩ := p
    have hkl : k ≠ l := (mem_offDiag.mp hp).2.2
    dsimp only [g]
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l; simp [hv i j hij, hij, hij.symm]; ring
      · simp [hc i j l hij hkl (Ne.symm hlj), hkl.symm, hlj, hij]
    by_cases hkj : k = j
    · subst k
      by_cases hli : l = i
      · subst l; rw [hs j i]; simp [hv i j hij, hij, hij.symm]; ring
      · rw [hs i j]
        simp [hc j i l hij.symm hkl (Ne.symm hli), hkl.symm, hli, hij.symm]
    by_cases hli : l = i
    · subst l; rw [hs k i]
      simp [hc i j k hij (Ne.symm hki) (Ne.symm hkj), hki, hkj, hij]
    by_cases hlj : l = j
    · subst l; rw [hs i j, hs k j]
      simp [hc j i k hij.symm (Ne.symm hkj) (Ne.symm hki), hki, hkj, hij.symm]
    simp [hd i j k l hij hkl (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj),
      hki, hkj, hli, hlj]
  rw [sum_congr rfl row, sum_add_distrib, sum_add_distrib, offDiag_sum_endpoints]
  simp [g, sum_add_distrib, hij, hij.symm]
  ring

end ELU
