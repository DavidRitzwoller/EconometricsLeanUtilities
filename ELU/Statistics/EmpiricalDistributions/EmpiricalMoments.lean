/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalTransfer
public import ELU.Statistics.EmpiricalDistributions.ProbabilityMoment
public import ELU.Statistics.EmpiricalDistributions.GaussianIQR

/-!
# Empirical distribution limits from oracle moments and mean square perturbations
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
namespace ELU

theorem empiricalCDF_le_one {I : Type*} [Fintype I] [Nonempty I] (X : I → ℝ) (x : ℝ) :
    empiricalCDF X x ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  rw [empiricalCDF, div_le_iff₀ hn]
  refine (sum_le_sum (s := univ) (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
  split <;> norm_num

theorem memLp_empiricalCDF {I Ω : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → I → ℝ}
    (hm : ∀ i, Measurable (fun ω ↦ X ω i)) (x : ℝ) :
    MemLp (fun ω ↦ empiricalCDF (X ω) x) 2 μ := by
  refine MemLp.of_bound (measurable_empiricalCDF hm x).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (empiricalCDF_nonneg _ _)]
    exact empiricalCDF_le_one _ _

variable {T : Type*} {Ω I : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
  {l : Filter T} {X Y : (i : T) → Ω i → I i → ℝ} {v : T → ℝ} {F : ℝ → ℝ}

omit [∀ t, Nonempty (I t)] in
theorem empiricalMSE_probability_zero (hv : ∀ᶠ t in l, 0 < v t)
    (hi : ∀ᶠ t in l, Integrable (fun ω ↦ empiricalMSE (X t ω) (Y t ω)) (μ t))
    (hm : Tendsto (fun t ↦ (∫ ω, empiricalMSE (X t ω) (Y t ω) ∂μ t) / v t) l (𝓝 0)) :
    Tendsto (fun x ↦ empiricalMSE (X x.1 x.2) (Y x.1 x.2) / v x.1)
      (probabilityFilter μ l) (𝓝 0) := by
  refine tendsto_probabilityFilter_of_first (X := fun t ω ↦ empiricalMSE (X t ω) (Y t ω) / v t)
    (hi.mono fun t h ↦ (h.div_const _).abs) (hm.congr' ?_)
  filter_upwards [hv] with t ht
  simp only [abs_of_nonneg (div_nonneg (empiricalMSE_nonneg _ _) ht.le), integral_div]

theorem empiricalCDF_limit (hv : ∀ᶠ t in l, 0 < v t)
    (hi : ∀ᶠ t in l, Integrable (fun ω ↦ empiricalMSE (X t ω) (Y t ω)) (μ t))
    (hm : Tendsto (fun t ↦ (∫ ω, empiricalMSE (X t ω) (Y t ω) ∂μ t) / v t) l (𝓝 0))
    (hy : ∀ t j, Measurable (fun ω ↦ Y t ω j))
    (he : ∀ y, Tendsto (fun t ↦ ∫ ω, empiricalCDF (Y t ω) (y * √(v t)) ∂μ t) l (𝓝 (F y)))
    (hs : ∀ y, Tendsto (fun t ↦ Var[fun ω ↦ empiricalCDF (Y t ω) (y * √(v t)); μ t]) l (𝓝 0))
    {z : ℝ} (hf : ContinuousAt F z) :
    Tendsto (fun x ↦ empiricalCDF (X x.1 x.2) (z * √(v x.1)))
      (probabilityFilter μ l) (𝓝 (F z)) := by
  exact tendsto_empiricalCDF_of_mse (I := fun x : (Σ t, Ω t) ↦ I x.1)
    (Y := fun x ↦ Y x.1 x.2) (X := fun x ↦ X x.1 x.2)
    (v := fun x ↦ v x.1) (F := F) (l := probabilityFilter μ l)
    ((probabilityFilter_index μ l).eventually hv)
    (fun y ↦ tendsto_probabilityFilter_of_variance (μ := μ) (l := l) (c := F y)
      (X := fun t ω ↦ empiricalCDF (Y t ω) (y * √(v t)))
      (.of_forall fun t ↦ memLp_empiricalCDF (X := Y t) (hy t) (y * √(v t))) (he y) (hs y))
    (empiricalMSE_probability_zero hv hi hm) hf

end ELU
