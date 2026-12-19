import BellFourier
import CycleWitness

open Matrix

namespace TwoAOneF

/-- Bell diagonality in the unnormalized basis of the frozen target at d=4. -/
def IsBellDiagonal4 (A : Operator) : Prop :=
  ∃ coeff : Fin 4 → Fin 4 → ℝ, ∀ a b : Index, A a b =
    ∑ m : Fin 4, ∑ k : Fin 4,
      (coeff m k : ℂ) * bellVector4 m k a * star (bellVector4 m k b) / 4

noncomputable def bellCoefficient4 (s : ℝ) (m k : Fin 4) : ℝ :=
  1 / 2 - s * (if k = 0 then cycleEigenvalue m else 0)

theorem bellExpansion_C :
    bellExpansion (fun m k => if k = 0 then cycleEigenvalue m else 0) = C := by
  ext a b
  exact bellExpansion_cycle_entry a b

theorem bellExpansion_W (s : ℝ) : bellExpansion (bellCoefficient4 s) = W s := by
  have he : bellCoefficient4 s =
      fun m k => (1 / 2 : ℝ) * 1 + (-s) * (if k = 0 then cycleEigenvalue m else 0) := by
    funext m k
    simp only [bellCoefficient4, mul_one, neg_mul, sub_eq_add_neg]
  rw [he, bellExpansion_linear, bellExpansion_one, bellExpansion_C]
  simp [W, sub_eq_add_neg]

theorem W_bellDiagonal (s : ℝ) : IsBellDiagonal4 (W s) :=
  ⟨bellCoefficient4 s, fun a b =>
    congrArg (fun A : Operator => A a b) (bellExpansion_W s).symm⟩

/-- Diagonal torus covariance with the exact entrywise convention of the target. -/
def IsTorusCovariant4 (A : Operator) : Prop :=
  ∀ u : Fin 4 → ℂ, (∀ i, u i * star (u i) = 1) →
    ∀ a b : Index, (u a.1 * star (u a.2)) * A a b *
      star (u b.1 * star (u b.2)) = A a b

private theorem torus_phase_unit (u : Fin 4 → ℂ) (hu : ∀ i, u i * star (u i) = 1)
    (a : Index) :
    (u a.1 * star (u a.2)) * star (u a.1 * star (u a.2)) = 1 := by
  rw [star_mul', star_star]
  calc
    _ = (u a.1 * star (u a.1)) * (u a.2 * star (u a.2)) := by ring
    _ = 1 := by rw [hu, hu, one_mul]

theorem one_torusCovariant : IsTorusCovariant4 (1 : Operator) := by
  intro u hu a b
  by_cases h : a = b
  · subst b
    simpa only [Matrix.one_apply_eq, mul_one] using torus_phase_unit u hu a
  · simp [h]

theorem C_torusCovariant : IsTorusCovariant4 C := by
  intro u hu a b
  by_cases he : a.1 = a.2 ∧ b.1 = b.2
  · have ha : u a.1 * star (u a.2) = 1 := by rw [he.1, hu]
    have hb : u b.1 * star (u b.2) = 1 := by rw [he.2, hu]
    simp only [ha, hb, star_one, one_mul, mul_one]
  · simp [C, he]

theorem W_torusCovariant (s : ℝ) : IsTorusCovariant4 (W s) := by
  intro u hu a b
  have h₁ := one_torusCovariant u hu a b
  have h₂ := C_torusCovariant u hu a b
  simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (1/2 : ℂ) * ((u a.1 * star (u a.2)) * (1 : Operator) a b *
          star (u b.1 * star (u b.2))) -
        (s : ℂ) * ((u a.1 * star (u a.2)) * C a b *
          star (u b.1 * star (u b.2))) := by ring
    _ = _ := by rw [h₁, h₂]

/-- The paired local torus phases preserve complex product expectations. -/
theorem quadratic_torus (A : Operator) (hA : IsTorusCovariant4 A)
    (u : Fin 4 → ℂ) (hu : ∀ i, u i * star (u i) = 1)
    (x y : Fin 4 → ℂ) :
    quadratic A (prodVec (fun i => u i * x i) (fun i => star (u i) * y i)) =
      quadratic A (prodVec x y) := by
  have hu' : ∀ i, (fun j => star (u j)) i * star ((fun j => star (u j)) i) = 1 := by
    intro i
    simpa only [star_star, mul_comm] using hu i
  have hvariant (a b : Index) :
      star (u a.1 * star (u a.2)) * A a b * (u b.1 * star (u b.2)) = A a b := by
    simpa only [star_mul', star_star] using hA (fun i => star (u i)) hu' a b
  simp only [quadratic, dotProduct, Matrix.mulVec, prodVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = (star (u a.1 * star (u a.2)) * A a b * (u b.1 * star (u b.2))) *
        (star (x a.1 * y a.2) * (x b.1 * y b.2)) := by
      simp only [star_mul', star_star]
      ring
    _ = _ := by rw [hvariant]; ring

end TwoAOneF
