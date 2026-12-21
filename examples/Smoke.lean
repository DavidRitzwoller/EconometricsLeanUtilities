/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
import ELU

/-!
# Environment smoke example

This application of an existing Mathlib theorem checks the package environment.
It is not an ELU mathematical contribution.
-/

example (x : ℝ) : x + 0 = x := add_zero x
