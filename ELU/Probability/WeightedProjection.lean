/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.TripleProjection
public import ELU.Probability.EfronStein
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted second moments of conditionally centered sums

Terms with distinct sets of active coordinates are orthogonal. Repeated
sets are allowed. The bound uses the total weight at a given set of
coordinates and the sum of the remaining second moment factors.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq κ]

omit [IsProbabilityMeasure μ] in
theorem weighted_cross_integral {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf' : (∫ ω, f ω ^ 2 ∂μ) ≤ a * b) (hg' : (∫ ω, g ω ^ 2 ∂μ) ≤ c * d) :
    (∫ ω, f ω * g ω ∂μ) ≤ (a * d + c * b) / 2 := by
  have he {v : Ω → ℝ} (hv : MemLp v 2 μ) :
      ‖hv.toLp v‖ ^ 2 = ∫ ω, v ω ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    simp [hx]
  have h : (∫ ω, f ω * g ω ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  rw [h]
  refine (real_inner_le_norm _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, he hf, he hg]
  refine (mul_le_mul hf' hg' (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans ?_
  nlinarith only [sq_nonneg (a * d - c * b)]

/-- Each summand is centered on omitting any active coordinate, and
measurable on omitting any other coordinate. No common law is needed. -/
theorem weighted_centered_sum_second (s : Finset ι) (sites : ι → Finset κ)
    (m : κ → MeasurableSpace Ω) (hle : ∀ r, m r ≤ mΩ)
    (Y : ι → Ω → ℝ) (a b : ι → ℝ) {C : ℝ}
    (hp : ∀ p ∈ s, MemLp (Y p) 2 μ)
    (hl : ∀ p ∈ s, ∀ r ∉ sites p, Measurable[m r] (Y p))
    (hz : ∀ p ∈ s, ∀ r ∈ sites p, μ[Y p | m r] =ᵐ[μ] fun _ ↦ 0)
    (ha : ∀ p ∈ s, 0 ≤ a p) (hb : ∀ p ∈ s, 0 ≤ b p)
    (he : ∀ p ∈ s, (∫ ω, Y p ω ^ 2 ∂μ) ≤ a p * b p)
    (hc : ∀ p ∈ s, (∑ q ∈ s, if sites q = sites p then a q else 0) ≤ C) :
    (∫ ω, (∑ p ∈ s, Y p ω) ^ 2 ∂μ) ≤ C * ∑ p ∈ s, b p := by
  let F := fun p q ↦ (if sites q = sites p then a q else 0) * b p
  have hi (p) (h : p ∈ s) (q) (hq : q ∈ s) :
      Integrable (fun ω ↦ Y p ω * Y q ω) μ := (hp p h).integrable_mul (hp q hq)
  have ho (p) (h : p ∈ s) (q) (hq : q ∈ s) (hn : ¬ sites p ⊆ sites q) :
      (∫ ω, Y p ω * Y q ω ∂μ) = 0 := by
    obtain ⟨r, hr, hr'⟩ := not_subset.mp hn
    exact triple_orthogonal (hle r) (hp p h) (hp q hq) (hl q hq r hr') (hz p h r hr)
  have hu (p) (h : p ∈ s) (q) (hq : q ∈ s) :
      (∫ ω, Y p ω * Y q ω ∂μ) ≤ (F q p + F p q) / 2 := by
    by_cases ht : sites p = sites q
    · simp only [F, ite_eq_left ht, ite_eq_left ht.symm]
      exact weighted_cross_integral (hp p h) (hp q hq) (ha p h) (hb p h) (ha q hq)
        (hb q hq) (he p h) (he q hq)
    simp only [F, ite_eq_right ht, ite_eq_right (Ne.symm ht), zero_mul, zero_add, zero_div]
    by_cases hn : sites p ⊆ sites q
    · simp_rw [mul_comm (Y p _)]
      exact (ho q hq p h (fun e ↦ ht (Subset.antisymm hn e))).le
    exact (ho p h q hq hn).le
  have hf : (∑ p ∈ s, ∑ q ∈ s, F p q) ≤ C * ∑ p ∈ s, b p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    unfold F
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc p h) (hb p h)
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun p h ↦ integrable_finsetSum _ (hi p h)]
  refine le_trans (b := ∑ p ∈ s, ∑ q ∈ s, (F q p + F p q) / 2) ?_ ?_
  · apply sum_le_sum
    intro p h
    rw [integral_finsetSum _ (hi p h)]
    exact sum_le_sum (hu p h)
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun p q ↦ F q p)]
  rw [← mul_sum]
  linarith only [hf]

end ELU
