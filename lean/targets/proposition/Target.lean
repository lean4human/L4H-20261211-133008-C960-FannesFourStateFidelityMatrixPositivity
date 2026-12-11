import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

def wishpool_target_prop : Prop :=
  ¬ (∀ (d : ℕ) (ρ : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (p : Fin 4 → ℝ),
    0 < d →
    (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) →
    (∀ i, 0 ≤ p i) →
    (∑ i, p i) = 1 →
    let fidelityMatrix : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
      let rootρ := CFC.sqrt (ρ i)
      let rootFidelity : ℝ := (Matrix.trace (CFC.sqrt (rootρ * ρ j * rootρ))).re
      ((Real.sqrt (p i * p j) * rootFidelity ^ 2 : ℝ) : ℂ)
    fidelityMatrix.PosSemidef)
