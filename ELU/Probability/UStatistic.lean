/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
public import ELU.Probability.Hoeffding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact variance of a symmetric order-two U-statistic under iid sampling
-/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory

namespace ELU
variable {n : ℕ} {E Ω : Type*} [MeasurableSpace Ω]

variable [MeasurableSpace E] {μ : Measure Ω}
    {ν : Measure E} [IsProbabilityMeasure ν]

/-- Shared-index covariance is the variance of the first projection.
The law of the triple and its two relevant marginals are explicit. -/
theorem hoeffding_overlap (f : E × E → ℝ) (hf : Measurable f)
    (h2 : MemLp f 2 (ν.prod ν)) (X Y Z : Ω → E)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hxy : μ.map (fun ω ↦ (X ω, Y ω)) = ν.prod ν)
    (hxz : μ.map (fun ω ↦ (X ω, Z ω)) = ν.prod ν)
    (hxyz : μ.map (fun ω ↦ ((X ω, Y ω), Z ω)) = (ν.prod ν).prod ν) :
    covariance (fun ω ↦ f (X ω, Y ω)) (fun ω ↦ f (X ω, Z ω)) μ =
      variance (fun x ↦ ∫ y, f (x, y) ∂ν) ν := by
  let a := ∫ z, f z ∂ν.prod ν
  let g := fun z ↦ f z - a
  have hg : Measurable g := hf.sub measurable_const
  have hg2 : MemLp g 2 (ν.prod ν) := h2.sub (memLp_const _)
  have mean (W : Ω → E) (hw : Measurable W)
      (h : μ.map (fun ω ↦ (X ω, W ω)) = ν.prod ν) :
      (∫ ω, f (X ω, W ω) ∂μ) = a := by
    unfold a
    rw [← h, integral_map (hx.prodMk hw).aemeasurable hf.aestronglyMeasurable]
  have lp (W : Ω → E) (hw : Measurable W)
      (h : μ.map (fun ω ↦ (X ω, W ω)) = ν.prod ν) :
      MemLp (fun ω ↦ g (X ω, W ω)) 2 μ :=
    (memLp_map_measure_iff hg.aestronglyMeasurable (hx.prodMk hw).aemeasurable).mp
      (by rw [h]; exact hg2)
  let F := fun z : (E × E) × E ↦ g z.1 * g (z.1.1, z.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hm := ((hx.prodMk hy).prodMk hz).aemeasurable (μ := μ)
  have hi : Integrable F ((ν.prod ν).prod ν) := by
    rw [← hxyz, integrable_map_measure hF.aestronglyMeasurable hm]
    exact (lp Y hy hxy).integrable_mul (lp Z hz hxz)
  have hi' := hi.integral_prod_left
  have hfm := h2.integrable (by norm_num)
  rw [covariance, mean Y hy hxy, mean Z hz hxz,
    variance_eq_integral hfm.integral_prod_left.aemeasurable, ← integral_prod f hfm]
  change (∫ ω, F ((X ω, Y ω), Z ω) ∂μ) = _
  rw [← integral_map hm hF.aestronglyMeasurable, hxyz, integral_prod F hi,
    integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards [hfm.prod_right_ae] with x h
  simp only [F, integral_const_mul, integral_mul_const, pow_two]
  unfold g a
  rw [integral_sub h (integrable_const _)]
  simp

/-- Exact mean and variance of the symmetric order-two U-statistic.
No centering assumption is needed. The overlap term is the variance of
the first marginal integral, which is unchanged by subtracting the mean. -/
theorem uStatisticTwo_moments [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (X : Fin n → Ω → E)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = ν)
    (f : E × E → ℝ) (hf : Measurable f) (hs : ∀ x y, f (x, y) = f (y, x))
    (h2 : MemLp f 2 (ν.prod ν)) :
    let U := fun ω ↦ uStatisticTwo f (fun i ↦ X i ω)
    MemLp U 2 μ ∧ (∫ ω, U ω ∂μ) = (∫ z, f z ∂ν.prod ν) ∧
      variance U μ = 2 / (n * ((n : ℝ) - 1)) *
        (variance f (ν.prod ν) + 2 * ((n : ℝ) - 2) *
          variance (fun x ↦ ∫ y, f (x, y) ∂ν) ν) := by
  let Y := fun i j ω ↦ f (X i ω, X j ω)
  let P := (univ : Finset (Fin n)).offDiag
  let T := ∑ p ∈ P, Y p.1 p.2
  let N := (n : ℝ) * (n - 1 : ℝ)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nz : N ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have law (i j : Fin n) (h : i ≠ j) :
      μ.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
    rw [(hi.indepFun h).map_prod_eq_prod_map_map (hm i).aemeasurable
        (hm j).aemeasurable, hl, hl]
  have lp (i j : Fin n) (h : i ≠ j) : MemLp (Y i j) 2 μ :=
    (memLp_map_measure_iff hf.aestronglyMeasurable ((hm i).prodMk (hm j)).aemeasurable).mp
      (by rw [law i j h]; exact h2)
  have hlp (p : Fin n × Fin n) (hp : p ∈ P) : MemLp (Y p.1 p.2) 2 μ :=
    lp _ _ (mem_offDiag.mp hp).2.2
  have hT : MemLp T 2 μ := memLp_finsetSum' P hlp
  have hmean : (∫ ω, T ω ∂μ) = N * ∫ z, f z ∂ν.prod ν := by
    simp only [T, Finset.sum_apply]
    rw [integral_finsetSum _ (fun p hp ↦ (hlp p hp).integrable (by norm_num))]
    have he (p : Fin n × Fin n) (hp : p ∈ P) :
        (∫ ω, Y p.1 p.2 ω ∂μ) = ∫ z, f z ∂ν.prod ν := by
      rw [← law _ _ (mem_offDiag.mp hp).2.2, integral_map
        ((hm p.1).prodMk (hm p.2)).aemeasurable hf.aestronglyMeasurable]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, offDiag_real_card hn]
  let v := variance f (ν.prod ν)
  let c := variance (fun x ↦ ∫ y, f (x, y) ∂ν) ν
  have row (p : Fin n × Fin n) (hp : p ∈ P) :
      (∑ q ∈ P, covariance (Y p.1 p.2) (Y q.1 q.2) μ) =
        2 * v + 4 * ((n : ℝ) - 2) * c := by
    refine ordered_pair_covariance_sum μ Y v c (fun i j ↦ funext fun ω ↦ hs _ _)
      ?_ ?_ ?_ _ _ (mem_offDiag.mp hp).2.2
    · intro i j h
      unfold v
      rw [covariance_self (lp i j h).aemeasurable, ← law i j h,
        variance_map hf.aemeasurable ((hm i).prodMk (hm j)).aemeasurable]
      rfl
    · intro i j k hij hik hjk
      apply hoeffding_overlap f hf h2 _ _ _ (hm i) (hm j) (hm k) (law i j hij) (law i k hik)
      rw [(hi.indepFun_prodMk hm i j k hik hjk).map_prod_eq_prod_map_map
        ((hm i).prodMk (hm j)).aemeasurable (hm k).aemeasurable, law i j hij, hl]
    · intro i j k l hij hkl hik hil hjk hjl
      exact ((hi.indepFun_prodMk_prodMk hm i j k l hik hil hjk hjl).comp hf hf).covariance_eq_zero
        (lp i j hij) (lp k l hkl)
  have hvar : variance T μ = N * (2 * v + 4 * ((n : ℝ) - 2) * c) := by
    rw [show T = ∑ p ∈ P, Y p.1 p.2 from rfl, variance_sum' hlp,
      sum_congr rfl row, sum_const, nsmul_eq_mul, offDiag_real_card hn]
  have hu : (fun ω ↦ uStatisticTwo f (fun i ↦ X i ω)) = fun ω ↦ N⁻¹ * T ω := by
    funext ω
    simp only [uStatisticTwo, N, T, P, Y, Finset.sum_apply, div_eq_inv_mul]
  dsimp only
  rw [hu]
  refine ⟨hT.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, hmean, inv_mul_cancel_left₀ nz]
  · rw [variance_const_mul, hvar]
    change N⁻¹ ^ 2 * (N * _) = 2 / N * (v + 2 * ((n : ℝ) - 2) * c)
    field_simp
    ring

omit [MeasurableSpace E] in
/-- Symmetrizing a directed kernel by addition doubles its ordered average. -/
theorem uStatisticTwo_symmetrize (f : E × E → ℝ) (x : Fin n → E) :
    uStatisticTwo (fun z ↦ f z + f z.swap) x = 2 * uStatisticTwo f x := by
  let P := (univ : Finset (Fin n)).offDiag
  have hswap : (∑ p ∈ P, f (x p.2, x p.1)) = ∑ p ∈ P, f (x p.1, x p.2) := by
    refine sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hp).2.2.symm⟩
    · exact fun _ _ _ _ h ↦ Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hp).2.2.symm⟩,
        Prod.swap_swap _⟩
  unfold uStatisticTwo
  simp only [sum_add_distrib, Prod.swap_prod_mk]
  rw [hswap]
  ring

end ELU
