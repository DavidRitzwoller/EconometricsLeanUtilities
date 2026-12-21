/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.WeightedExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A local exponential bound and a polynomial tail estimate

On the complement of a fixed neighborhood use the third weighted
moment to absorb a constant and a linear growth term.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W R X : Ω → ℝ} {A B K t c a b v : ℝ}

/-- Markov comparison of the affine bound to a cubic on the tail. -/
theorem affine_tail_cubic {r : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : c ≤ r) :
    a + b * r ≤ ((a / c + b) / c ^ 2) * r ^ 3 := by
  have hr0 := hc.le.trans hr
  calc
    _ ≤ (a / c + b) * r := by
      rw [add_mul]
      exact add_le_add_left ((div_mul_cancel₀ a hc.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hr (by positivity))) _
    _ = ((a / c + b) / c ^ 2) * c ^ 2 * r := by rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ ((a / c + b) / c ^ 2) * r ^ 2 * r := by gcongr
    _ = _ := by ring

theorem weighted_local_bound (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 4 * exp 1 * K * t ≤ 1 / 2)
    (hm : ∀ n : ℕ, (∫ ω, W ω * R ω ^ n ∂μ) ≤ B * (K * n) ^ n)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hl : ∀ ω, R ω ≤ c → |X ω| ≤ A * ((v ^ 2 + R ω ^ 2) * exp (t * R ω)))
    (hg : ∀ ω, c < R ω → |X ω| ≤ a + b * R ω) :
    (∫ ω, W ω * |X ω| ∂μ) ≤ A * (2 * (v ^ 2 * B + 4 * exp 2 * B * K ^ 2)) +
      ((a / c + b) / c ^ 2) * (B * (K * 3) ^ 3) := by
  let J := (a / c + b) / c ^ 2
  have hJ : 0 ≤ J := by unfold J; positivity
  obtain ⟨hi,he⟩ := weighted_exponential_remainder hw hr hn hp hB hK ht hs v hm
  have h3 := hm 3
  rw [Nat.cast_ofNat] at h3
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he hA)
    (mul_le_mul_of_nonneg_left h3 hJ))
  have hj := (hw.mul (hr.pow 3)).integrable
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul A) (hj.const_mul J)]
  refine integral_mono_of_nonneg (.of_forall fun ω ↦ mul_nonneg (hn ω) (abs_nonneg _))
    ((hi.const_mul A).add (hj.const_mul J)) (.of_forall fun ω ↦ ?_)
  have h0 := hn ω
  have h1 := hp ω
  have hh : |X ω| ≤ A * ((v ^ 2 + R ω ^ 2) * exp (t * R ω)) + J * R ω ^ 3 := by
    rcases le_or_gt (R ω) c with h | h
    · exact (hl ω h).trans (le_add_of_nonneg_right (by positivity))
    · exact ((hg ω h).trans (affine_tail_cubic hc ha hb h.le)).trans
        (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_left hh h0).trans_eq ?_
  dsimp only [Pi.add_apply]
  ring

end ELU
