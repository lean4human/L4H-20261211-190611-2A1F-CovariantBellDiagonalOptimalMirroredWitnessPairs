import Mathlib

def wishpool_target_prop : Prop :=
  ∃ d : ℕ,
    let Index := Fin d × Fin d
    let Operator := Matrix Index Index ℂ
    let expectation (w : Operator) (v : Index → ℂ) : ℝ :=
      (Finset.univ.sum (fun a : Index => star (v a) * (Matrix.mulVec w v) a)).re
    let positiveSemidefinite (w : Operator) : Prop :=
      Matrix.conjTranspose w = w ∧ ∀ v : Index → ℂ, 0 ≤ expectation w v
    let blockPositive (w : Operator) : Prop :=
      ∀ x y : Fin d → ℂ, 0 ≤ expectation w (fun a => x a.1 * y a.2)
    let optimalWitness (w : Operator) : Prop :=
      Matrix.conjTranspose w = w ∧
      blockPositive w ∧
      (∃ ρ : Operator, positiveSemidefinite ρ ∧ Matrix.trace ρ = 1 ∧
        (Matrix.trace (w * ρ)).re < 0) ∧
      ∀ (ε : ℝ) (p : Operator), 0 < ε → positiveSemidefinite p → p ≠ 0 →
        ¬ blockPositive (w - (ε : ℂ) • p)
    let root : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
    let bellVector (m k : Fin d) (a : Index) : ℂ :=
      if a.2.val = (a.1.val + k.val) % d then root ^ (m.val * a.1.val) else 0
    let bellDiagonal (w : Operator) : Prop :=
      ∃ c : Fin d → Fin d → ℝ, ∀ a b : Index,
        w a b = Finset.univ.sum (fun m : Fin d =>
          Finset.univ.sum (fun k : Fin d =>
            (c m k : ℂ) * bellVector m k a * star (bellVector m k b) / (d : ℂ)))
    let covariant (w : Operator) : Prop :=
      ∀ u : Fin d → ℂ, (∀ j : Fin d, u j * star (u j) = 1) →
        ∀ a b : Index,
          (u a.1 * star (u a.2)) * w a b * star (u b.1 * star (u b.2)) = w a b
    3 < d ∧
      ∃ (μ : ℝ) (w m : Operator),
        0 ≤ μ ∧
        w + m = (μ : ℂ) • (1 : Operator) ∧
        optimalWitness w ∧ optimalWitness m ∧
        bellDiagonal w ∧ bellDiagonal m ∧
        covariant w ∧ covariant m
