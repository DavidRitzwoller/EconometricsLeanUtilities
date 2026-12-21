/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.VariancePath
import Mathlib.Tactic.Linarith

/-!
# Taylor and transport bounds for Gaussian event probabilities

A small additive constant in the mass allows logarithmic
differentiation even on null events.
-/

@[expose] public section
open MeasureTheory Real Set
namespace ELU

variable {d : ℕ} {u v s t M L : ℝ} {A : Set (PairSample d)}

theorem varianceProb_change (hA : MeasurableSet A) (hd : 1 ≤ d)
    (hs : VarianceStep u s M) (ht : VarianceStep v t M) :
    |varianceProb A s t - varianceProb A u v| ≤ 32 * M * √d := by
  let U := variancePath u (s - u)
  let V := variancePath v (t - v)
  let G := fun x ↦ scoreMean A (U x) (V x) (s - u) (t - v)
  have hh := segment_change (F := fun x ↦ varianceProb A (U x) (V x)) (G := G)
    (fun x hx ↦ hasDerivAt_varianceProb (hs x hx).1 (ht x hx).1
      (hasDerivAt_variancePath _ _) (hasDerivAt_variancePath _ _) hA)
    (fun x hx ↦ scoreMean_uniform A hd (hs x hx).1 (ht x hx).1 (hs x hx).2 (ht x hx).2)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [U, V, variancePath_zero, variancePath_one] using hh

theorem varianceProb_transport_path (hA : MeasurableSet A)
    (hs : VarianceStep u s M) (ht : VarianceStep v t M) (hL : 1 ≤ L)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    let B := varianceProb A (variancePath u (s - u) y) (variancePath v (t - v) y) + exp (-L)
    let C := varianceProb A u v + exp (-L)
    let K := exp (8 * M * quadraticLevel d L)
    B ≤ C * K ∧ C ≤ B * K := by
  let U := variancePath u (s - u)
  let V := variancePath v (t - v)
  let G := fun x ↦ scoreMean A (U x) (V x) (s - u) (t - v)
  have hh := segment_relative_change (F := fun x ↦ varianceProb A (U x) (V x) + exp (-L))
    (G := G) (fun x hx ↦ (hasDerivAt_varianceProb (hs x hx).1 (ht x hx).1
      (hasDerivAt_variancePath _ _) (hasDerivAt_variancePath _ _) hA).add_const _)
    (fun _ _ ↦ add_pos_of_nonneg_of_pos (varianceProb_range _ _ _).1 (exp_pos _))
    (fun x hx ↦ scoreMean_bound A (hs x hx).1 (ht x hx).1 (hs x hx).2 (ht x hx).2 hL) hy
  simpa only [U, V, variancePath_zero] using hh

theorem varianceProb_transport (hA : MeasurableSet A)
    (hs : VarianceStep u s M) (ht : VarianceStep v t M) (hL : 1 ≤ L) :
    varianceProb A u v + exp (-L) ≤
      (varianceProb A s t + exp (-L)) * exp (8 * M * quadraticLevel d L) := by
  simpa only [variancePath_one] using
    (varianceProb_transport_path hA hs ht hL (right_mem_Icc.mpr zero_le_one)).2

theorem varianceProb_remainder (hA : MeasurableSet A)
    (hs : VarianceStep u s M) (ht : VarianceStep v t M) (hL : 1 ≤ L) :
    |varianceProb A s t - varianceProb A u v - scoreMean A u v (s - u) (t - v)| ≤
      258 * M ^ 2 * quadraticLevel d L ^ 2 * ((varianceProb A u v + exp (-L)) *
        exp (8 * M * quadraticLevel d L)) := by
  let U := variancePath u (s - u)
  let V := variancePath v (t - v)
  let G := fun x ↦ scoreMean A (U x) (V x) (s - u) (t - v)
  let H := fun x ↦ scoreSecond A (U x) (V x) (s - u) (t - v)
  have hh := segment_remainder (F := fun x ↦ varianceProb A (U x) (V x)) (G := G) (H := H)
    (fun x hx ↦ hasDerivAt_varianceProb (hs x hx).1 (ht x hx).1
      (hasDerivAt_variancePath _ _) (hasDerivAt_variancePath _ _) hA)
    (fun x hx ↦ hasDerivAt_scoreMean (hs x hx).1 (ht x hx).1
      (hasDerivAt_variancePath _ _) (hasDerivAt_variancePath _ _) hA)
    (fun x hx ↦ (scoreSecond_bound A (hs x hx).1 (ht x hx).1 (hs x hx).2 (ht x hx).2 hL).trans
      (mul_le_mul_of_nonneg_left (varianceProb_transport_path hA hs ht hL hx).1 (by positivity)))
  simpa only [G, U, V, variancePath_zero, variancePath_one] using hh

end ELU
