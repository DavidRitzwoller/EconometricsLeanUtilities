import ELU.Statistics.Selection.BlockAveraging

open ELU MeasureTheory

-- Blocks of three in a sample of seven give all coordinates exactly
-- the same weight, without throwing away the seventh observation.
example (x : Fin 7 → ℝ) :
    sampleMean (fun j ↦ sampleMean (fun i ↦ x
      (cyclicBlock (by decide : 3 ≤ 7) j i))) = sampleMean x :=
  sampleMean_cyclic (by decide) _ _

-- A bound on every three-coordinate comparison controls the whole sample.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin 7 → ℝ} (hx : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    {t v : Ω → ℝ} (ht : MemLp t 2 μ) (hv : Integrable v μ)
    {R : ℝ} (h : ∀ e : Fin 3 ↪ Fin 7,
      (∫ ω, blockLoss (fun i ↦ X ω (e i)) (t ω) (v ω) ∂μ) ≤ R) :
    (∫ ω, blockLoss (X ω) (t ω) (v ω) ∂μ) ≤ R :=
  expected_loss_cyclic (by decide : 0 < 3) (by decide) hx ht hv h
