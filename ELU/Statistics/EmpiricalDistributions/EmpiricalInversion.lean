/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalQuantile

/-!
# Inversion of pointwise limits of finite empirical distributions
-/

@[expose] public section
open Filter Set
open scoped Topology
namespace ELU

variable {T : Type*} {I : T → Type*} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
  {l : Filter T} {a : T → ℝ} {X : (t : T) → I t → ℝ} {F : ℝ → ℝ} {q z : ℝ}

/-- Pointwise convergence at fixed normalized cutoffs suffices. The conclusion
retains the unscaled empirical quantile and divides it by the original scale. -/
theorem tendsto_empiricalQuantile_div (ha : ∀ᶠ t in l, 0 < a t)
    (h : ∀ x, Tendsto (fun t ↦ empiricalCDF (X t) (x * a t)) l (𝓝 (F x)))
    (hf : StrictMono F) (hz : z ∈ Ioc (0 : ℝ) 1) (hq : F q = z) :
    Tendsto (fun t ↦ empiricalQuantile (X t) z / a t) l (𝓝 q) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    have h1 := (h y).eventually (gt_mem_nhds ((hf hy').trans_eq hq))
    filter_upwards [ha,h1] with t ht h2
    exact hy.trans_le ((le_div_iff₀ ht).mpr (le_empiricalQuantile hz.2 h2))
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    have h1 := (h y).eventually (lt_mem_nhds (hq.symm.trans_lt (hf hy)))
    filter_upwards [ha,h1] with t ht h2
    exact ((div_le_iff₀ ht).mpr (empiricalQuantile_le hz.1
      (le_of_lt h2))).trans_lt hy'

end ELU
