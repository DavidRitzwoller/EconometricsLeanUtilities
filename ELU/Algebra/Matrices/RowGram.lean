/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Inner products of rows of a finite array
-/

@[expose] public section
open Finset
namespace ELU

variable {I J : Type*} [Fintype J]

/-- Unnormalized row inner product before or after a linear operation. -/
noncomputable def rowGram (x : J → I → ℝ) (i k : I) : ℝ :=
  ∑ j, x j i * x j k

end ELU
