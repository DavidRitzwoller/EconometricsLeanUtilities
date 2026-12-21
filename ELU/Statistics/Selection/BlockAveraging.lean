/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.CyclicBlocks
import Mathlib.Tactic.Linarith

/-!
# Expected loss from average comparisons on fixed-size blocks

The random reference mean and variance may depend on all coordinates.
The block comparison need not be independent across different blocks.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m d : ℕ} {X : Ω → Fin d → ℝ} {t v : Ω → ℝ}

theorem integrable_sampleMean (hx : ∀ j, Integrable (fun ω ↦ X ω j) μ) :
    Integrable (fun ω ↦ sampleMean (X ω)) μ := by
  unfold sampleMean
  exact (integrable_finsetSum _ (fun i _ ↦ hx i)).div_const _

theorem integrable_blockLoss (hx : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ)
    (ht : MemLp t 2 μ) (hv : Integrable v μ) :
    Integrable (fun ω ↦ blockLoss (X ω) (t ω) (v ω)) μ := by
  have hu := memLp_sampleMean (X := fun j ω ↦ X ω j) hx
  exact ((hu.sub ht).integrable_sq).add ((integrable_zero Ω ℝ μ).sup
    ((hv.div_const 8).sub (sampleSpread_integrable hx)))

theorem expected_loss_cyclic (hm : 0 < m) (hd : m ≤ d)
    (hx : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (ht : MemLp t 2 μ) (hv : Integrable v μ)
    {R : ℝ} (hb : ∀ e : Fin m ↪ Fin d,
      (∫ ω, blockLoss (fun i ↦ X ω (e i)) (t ω) (v ω) ∂μ) ≤ R) :
    (∫ ω, blockLoss (X ω) (t ω) (v ω) ∂μ) ≤ R := by
  have hd' := hm.trans_le hd
  let := NeZero.mk hd'.ne'
  let Y := fun ω j ↦ blockLoss (fun i ↦ X ω (cyclicBlock hd j i)) (t ω) (v ω)
  have hy (j) : Integrable (fun ω ↦ Y ω j) μ :=
    integrable_blockLoss (X := fun ω i ↦ X ω (cyclicBlock hd j i))
      (fun i ↦ hx _) ht hv
  refine (integral_mono (integrable_blockLoss hx ht hv) (integrable_sampleMean hy)
    (fun ω ↦ blockLoss_cyclic hm hd (X ω) (t ω) (v ω))).trans ?_
  rw [integral_sampleMean hy]
  exact (sampleMean_mono (fun j ↦ hb (cyclicBlock hd j))).trans_eq (sampleMean_const hd' R)

end ELU
