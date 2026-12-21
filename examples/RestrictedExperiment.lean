import ELU.Probability.RestrictedExperiment

open ELU MeasureTheory

-- Lose one vertex from a perfect matching. Each layer loses
-- exactly two directed entries.
example {R : Type*} {s n : ℕ} (v : Fin s → Pairing R (Fin (n + 1)))
    (w : Fin s → ℝ) (θ : ℝ) :
    let f : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
    (∑ i, ∑ k, restrictedMatchingCov f θ w v i k) =
      (n : ℝ) + (n - 1 : ℝ) * θ * ∑ j, w j := by
  intro f
  rw [restrictedMatchingCov_total _ _ _ _ le_rfl, Nat.cast_add, Nat.cast_one]
  ring

-- Under the same mean, ignoring the first vertex is a
-- deterministic operation on observed data.
example {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : A.PosSemidef) (m : Unit → ℝ) {E : Set (Unit → Fin n → ℝ)} (he : MeasurableSet E) :
    (shiftedArrayLaw (A.submatrix Fin.succ Fin.succ) m).real E =
      (shiftedArrayLaw A m).real {y | (fun d i ↦ y d i.succ) ∈ E} :=
  shiftedArrayLaw_restrict_real h m Fin.succ he
