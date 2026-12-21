/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverting a uniform logarithmic tail estimate

A simultaneous upper-tail constraint is a closed ray. An estimate at each
fixed positive multiplier brackets the endpoint at one minus and one plus
any small fixed tolerance. The index set may change along the filter.
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {I : T → Type*} {l : Filter T}
    {p : (t : T) → I t → ℝ → ℝ} {v a q : T → ℝ} {η : ℝ}

/-- At each fixed multiple of the reference scale, the log probabilities,
divided by the log inverse baseline, have a common quadratic limit. The
explicit positivity condition excludes taking a real logarithm of zero. -/
def UniformLogTail (l : Filter T) (p : (t : T) → I t → ℝ → ℝ)
    (v a : T → ℝ) (η : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ i,
    0 < p t i (κ * a t) ∧
    |log (p t i (κ * a t)) / log (v t)⁻¹ + κ ^ 2 * η| < ε

/-- Comparison with a power of the baseline on the logarithmic scale. -/
theorem log_ratio_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y < 1) (r : ℝ) :
    log x / log y⁻¹ < -r ↔ x < y ^ r := by
  rw [div_lt_iff₀ (log_pos ((one_lt_inv₀ hy).mpr hy')), log_inv, neg_mul_neg,
    ← log_rpow hy, log_lt_log_iff hx (rpow_pos_of_pos hy _)]

/-- The reverse strict probability comparison uses the same normalization. -/
theorem lt_log_ratio_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y < 1) (r : ℝ) :
    -r < log x / log y⁻¹ ↔ y ^ r < x := by
  rw [lt_div_iff₀ (log_pos ((one_lt_inv₀ hy).mpr hy')), log_inv, neg_mul_neg,
    ← log_rpow hy, log_lt_log_iff (rpow_pos_of_pos hy _) hx]

/-- Both inequalities hold simultaneously over the varying index set. -/
theorem UniformLogTail.brackets (h : UniformLogTail l p v a η) (hη : 0 < η)
    (hv : ∀ᶠ t in l, 0 < v t ∧ v t < 1) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ t in l, ∀ i, v t ^ η < p t i ((1 - ε) * a t) ∧
      p t i ((1 + ε) * a t) < v t ^ η := by
  have hl : 0 < η - (1 - ε) ^ 2 * η := by
    have hm : (1 - ε) ^ 2 < 1 := by nlinarith
    nlinarith
  have hu : 0 < (1 + ε) ^ 2 * η - η := by
    have hm : 1 < (1 + ε) ^ 2 := by nlinarith
    nlinarith
  filter_upwards [hv, h (1 - ε) (by linarith) _ hl, h (1 + ε) (by linarith) _ hu]
    with t ht ht₁ ht₂ i
  obtain ⟨hp, hp'⟩ := ht₁ i
  obtain ⟨hr, hr'⟩ := ht₂ i
  refine ⟨(lt_log_ratio_iff hp ht.1 ht.2 η).mp ?_, (log_ratio_lt_iff hr ht.1 ht.2 η).mp ?_⟩
  · linarith only [(abs_lt.mp hp').1]
  · linarith only [(abs_lt.mp hr').2]

/-- A uniform logarithmic approximation and a closed ray characterize
the first-order asymptotic of its endpoint. -/
theorem UniformLogTail.tendsto_endpoint (h : UniformLogTail l p v a η) (hη : 0 < η)
    (hv : ∀ᶠ t in l, 0 < v t ∧ v t < 1) (ha : ∀ᶠ t in l, 0 < a t)
    (hi : ∀ᶠ t in l, Nonempty (I t))
    (hq : ∀ᶠ t in l, ∀ x : ℝ, 0 ≤ x → (q t ≤ x ↔ ∀ i, p t i x ≤ v t ^ η)) :
    Tendsto (fun t ↦ q t / a t) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  filter_upwards [h.brackets hη hv hδ hδ', ha, hi, hq] with t ht hat hit hqt
  obtain ⟨i⟩ := hit
  have hl : (1 - δ) * a t < q t := by
    by_contra! hn
    exact (ht i).1.not_ge ((hqt _ (mul_nonneg (sub_nonneg.mpr hδ'.le) hat.le)).mp hn i)
  have hu : q t ≤ (1 + δ) * a t :=
    (hqt _ (by positivity)).mpr fun j ↦ (ht j).2.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [(lt_div_iff₀ hat).mpr hl, hδε]
  · linarith only [(div_le_iff₀ hat).mpr hu, hδε]

end ELU
