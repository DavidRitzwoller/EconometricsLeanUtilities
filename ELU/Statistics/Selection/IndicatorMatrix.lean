/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.QuadraticChange
import Mathlib.Tactic.Ring

/-!
# Symmetric random matrices built from events
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU
variable {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Matrix I I ℝ} {r : ℝ}

/-- The matrix has finite range when all entries take one of two fixed values. -/
theorem matrixChoice_binary [Finite I] (h : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hs : ∀ ω i j, A ω i j = A ω j i) (hb : ∀ ω i j, A ω i j = 0 ∨ A ω i j = r) :
    MatrixChoice A := by
  classical
  let := Fintype.ofFinite I
  refine ⟨Measurable.of_eval_matrix _ h, ?_, fun ω ↦ IsHermitian.ext (fun i j ↦ hs ω j i)⟩
  let f := fun b : I → I → Bool ↦ Matrix.of fun i j ↦ if b i j then r else 0
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨ω,rfl⟩
  refine ⟨fun i j ↦ decide (A ω i j = r), ?_⟩
  ext i j
  simp only [f, Matrix.of_apply, decide_eq_true_eq]
  split
  · exact (by assumption : A ω i j = r).symm
  · exact ((hb ω i j).resolve_right (by assumption)).symm

theorem MatrixChoice.scale [Finite I] (h : MatrixChoice A) (c : ℝ) :
    MatrixChoice (fun ω ↦ c • A ω) := by
  refine ⟨Measurable.of_eval_matrix _ (fun i j ↦ measurable_const.mul
    h.measurable.eval_matrix), ?_, ?_⟩
  · refine (h.finite.image (fun a ↦ c • a)).subset ?_
    rintro _ ⟨ω,rfl⟩
    exact ⟨A ω,Set.mem_range_self ω,rfl⟩
  · intro ω
    rw [IsHermitian, conjTranspose_smul, (h.symmetric ω).eq, star_trivial]

variable [Fintype I]

theorem quadraticValue_scale (A : Matrix I I ℝ) (c : ℝ) (x : I → ℝ) :
    quadraticValue (c • A) x = c * quadraticValue A x := by
  simp only [quadraticValue, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

theorem quadraticVariance_scale (A M : Matrix I I ℝ) (c : ℝ) :
    quadraticVariance (c • A) M = c ^ 2 * quadraticVariance A M := by
  simp only [quadraticVariance, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

theorem quadraticCost_scale (A M : Matrix I I ℝ) (c : ℝ) :
    quadraticCost (c • A) M = c ^ 2 * quadraticCost A M := by
  rw [quadraticCost, quadraticVariance_scale, Matrix.smul_mul, trace_smul, smul_eq_mul,
    quadraticCost, mul_add, mul_pow]

end ELU
