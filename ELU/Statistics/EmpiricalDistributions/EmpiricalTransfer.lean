/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalComparison
import Mathlib.Tactic.Linarith

/-!
# Transfer of an empirical distribution limit at a continuous point
-/

@[expose] public section
open Filter Real Set
open scoped Topology
namespace ELU

variable {T : Type*} {I : T → Type*} [∀ t, Fintype (I t)]
  {l : Filter T} {v : T → ℝ} {X Y : (t : T) → I t → ℝ} {F : ℝ → ℝ} {x : ℝ}

theorem tendsto_empiricalCDF_of_mse (hv : ∀ᶠ t in l, 0 < v t)
    (ho : ∀ y, Tendsto (fun t ↦ empiricalCDF (Y t) (y * √(v t))) l (𝓝 (F y)))
    (hm : Tendsto (fun t ↦ empiricalMSE (X t) (Y t) / v t) l (𝓝 0))
    (hf : ContinuousAt F x) :
    Tendsto (fun t ↦ empiricalCDF (X t) (x * √(v t))) l (𝓝 (F x)) := by
  have h0 (ε : ℝ) : Tendsto (fun t ↦ empiricalMSE (X t) (Y t) / v t / ε ^ 2) l (𝓝 0) := by
    simpa only [zero_div] using hm.div_const (ε ^ 2)
  rw [tendsto_order]
  constructor
  · intro z hz
    have hy : ∀ᶠ y in 𝓝[<] x, z < F y :=
      (hf.continuousWithinAt (s := Iio x)).eventually (lt_mem_nhds hz)
    obtain ⟨y, hxy, hyz⟩ := ((eventually_mem_nhdsWithin).and hy).exists
    have he : 0 < x - y := sub_pos.mpr hxy
    have h1 := (ho y).sub (h0 (x - y))
    rw [sub_zero] at h1
    filter_upwards [hv, h1.eventually (lt_mem_nhds hyz)] with t ht hh
    have h2 := (empiricalCDF_sandwich (X t) (Y t) x ht he).1
    rw [sub_sub_cancel] at h2
    exact lt_of_lt_of_le hh h2
  · intro z hz
    have hy : ∀ᶠ y in 𝓝[>] x, F y < z :=
      (hf.continuousWithinAt (s := Ioi x)).eventually (gt_mem_nhds hz)
    obtain ⟨y, hxy, hyz⟩ := ((eventually_mem_nhdsWithin).and hy).exists
    have he : 0 < y - x := sub_pos.mpr hxy
    have h1 := (ho y).add (h0 (y - x))
    rw [add_zero] at h1
    filter_upwards [hv, h1.eventually (gt_mem_nhds hyz)] with t ht hh
    have h2 := (empiricalCDF_sandwich (X t) (Y t) x ht he).2
    rw [add_sub_cancel] at h2
    exact lt_of_le_of_lt h2 hh

end ELU
