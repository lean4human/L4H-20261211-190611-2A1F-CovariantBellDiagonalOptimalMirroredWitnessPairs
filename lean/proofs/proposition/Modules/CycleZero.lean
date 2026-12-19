import CycleWitness

open Matrix
open scoped BigOperators

namespace TwoAOneF

private theorem quadratic_W_coordinates (s : ℝ) (x y : Fin 4 → ℂ) :
    quadratic (W s) (prodVec x y) =
      (1/2 : ℂ) * (∑ i, (Complex.normSq (x i) : ℂ)) * (∑ i, (Complex.normSq (y i) : ℂ)) -
        (s : ℂ) * ∑ i : Fin 4, star (x i * y i) * ∑ j : Fin 4, cycle i j * (x j * y j) := by
  rw [W, quadratic_sub, quadratic_smul, quadratic_smul, quadratic_one_prodVec,
    quadratic_C_diagonal]
  simp only [prodVec, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

def edgeX (i : Fin 4) : Fin 4 → ℂ :=
  Pi.single i 1 + Pi.single (i + 1) 1

noncomputable def edgeY (s : ℝ) (i : Fin 4) : Fin 4 → ℂ :=
  Pi.single i 1 + Pi.single (i + 1) ((s : ℂ) * star h)

private theorem next_ne (i : Fin 4) : i + 1 ≠ i := by
  fin_cases i <;> decide

theorem edge_diagonal (s : ℝ) (i : Fin 4) :
    prodVec (edgeX i) (edgeY s i) (i,i) = 1 ∧
      prodVec (edgeX i) (edgeY s i) (i+1,i+1) = (s : ℂ) * star h := by
  simp [prodVec, edgeX, edgeY, next_ne i, Ne.symm (next_ne i)]

theorem edge_support (s : ℝ) (i k : Fin 4) (h₁ : k ≠ i) (h₂ : k ≠ i + 1) :
    edgeX i k = 0 ∧ edgeY s i k = 0 := by
  simp [edgeX, edgeY, h₁,h₂]

/-- Product vector saturating the block-positivity bound on a cycle edge. -/
theorem edge_product_zero (s : ℝ) (hs : s^2 = 1) (i : Fin 4) :
    quadratic (W s) (prodVec (edgeX i) (edgeY s i)) = 0 := by
  rw [quadratic_W_coordinates]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  all_goals fin_cases i
  all_goals
    apply Complex.ext <;>
      norm_num [edgeX, edgeY, Pi.single_apply, Fin.sum_univ_four, cycle, h,
        Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im]

def starX (i : Fin 4) : Fin 4 → ℂ :=
  Pi.single i 3 + Pi.single (i + 1) 5 + Pi.single (i + 2) 4

noncomputable def starY (s : ℝ) (i : Fin 4) : Fin 4 → ℂ :=
  Pi.single i ((s : ℂ) * h * 3) + Pi.single (i + 1) 5 +
    Pi.single (i + 2) ((s : ℂ) * star h * 4)

/-- The two leaves have diagonal moduli nine and sixteen.
The center has modulus twenty-five, so it saturates the bipartite bound. -/
theorem star_product_zero (s : ℝ) (hs : s^2 = 1) (i : Fin 4) :
    quadratic (W s) (prodVec (starX i) (starY s i)) = 0 := by
  rw [quadratic_W_coordinates]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  all_goals fin_cases i
  all_goals
    apply Complex.ext <;>
      norm_num [starX, starY, Pi.single_apply, Fin.sum_univ_four, cycle, h,
        Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im]

private theorem h_ne_zero : h ≠ 0 := by
  intro hz
  simpa [hz] using h_normSq

private theorem edge_cross (s : ℝ) (hs : s^2 = 1) (i : Fin 4) :
    prodVec (edgeX i) (edgeY s i) (i,i+1) ≠ 0 ∧
      prodVec (edgeX i) (edgeY s i) (i+1,i) ≠ 0 := by
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  simp [prodVec, edgeX, edgeY, next_ne i, Ne.symm (next_ne i), hn, h_ne_zero]

private theorem star_cross (s : ℝ) (hs : s^2 = 1) (i : Fin 4) :
    prodVec (starX i) (starY s i) (i,i+2) ≠ 0 ∧
      prodVec (starX i) (starY s i) (i+2,i) ≠ 0 := by
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  fin_cases i <;> norm_num [prodVec, starX, starY, Pi.single_apply, hn, h_ne_zero]

private theorem directions (i j : Fin 4) (hij : i ≠ j) :
    j = i+1 ∨ i = j+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> norm_num at *

/-- Every off-diagonal coordinate is nonzero on some product zero. -/
theorem exists_product_zero_off_diagonal (s : ℝ) (hs : s^2 = 1) (i j : Fin 4) (hij : i ≠ j) :
    ∃ x y : Fin 4 → ℂ, quadratic (W s) (prodVec x y) = 0 ∧ x i * y j ≠ 0 := by
  rcases directions i j hij with he | he | he
  · subst j
    exact ⟨edgeX i, edgeY s i, edge_product_zero s hs i, (edge_cross s hs i).1⟩
  · subst i
    exact ⟨edgeX j, edgeY s j, edge_product_zero s hs j, (edge_cross s hs j).2⟩
  · subst j
    exact ⟨starX i, starY s i, star_product_zero s hs i, (star_cross s hs i).1⟩

end TwoAOneF
