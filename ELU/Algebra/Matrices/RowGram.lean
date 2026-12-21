/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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
