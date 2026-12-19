import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

namespace TwoAOneF

abbrev Index := Fin 4 × Fin 4
abbrev Operator := Matrix Index Index ℂ

noncomputable def h : ℂ := (3 + 4 * Complex.I) / 5

noncomputable def cycle (i j : Fin 4) : ℂ :=
  if j = i + 1 then h else if i = j + 1 then star h else 0

noncomputable def C : Operator := fun i j =>
  if i.1 = i.2 ∧ j.1 = j.2 then cycle i.1 j.1 else 0

noncomputable def W (s : ℝ) : Operator := (1 / 2 : ℂ) • 1 - (s : ℂ) • C

def prodVec (x y : Fin 4 → ℂ) (a : Index) : ℂ := x a.1 * y a.2

def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

theorem h_normSq : Complex.normSq h = 1 := by
  norm_num [h, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re,
    Complex.mul_im, Complex.normSq_ofNat]

theorem h_norm : ‖h‖ = 1 := by
  rw [Complex.norm_def, h_normSq, Real.sqrt_one]

theorem cycle_star (i j : Fin 4) : star (cycle j i) = cycle i j := by
  fin_cases i <;> fin_cases j <;> norm_num [cycle]

theorem C_isHermitian : C.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, C]
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hi, hj, cycle_star]

theorem W_isHermitian (s : ℝ) : (W s).IsHermitian := by
  unfold W
  exact (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
    (C_isHermitian.smul (by simp [IsSelfAdjoint]))

theorem W_pair_sum : W 1 + W (-1) = (1 : Operator) := by
  simp [W, sub_neg_eq_add, sub_add_add_cancel, ← add_smul]
  norm_num

theorem quadratic_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (A - B) v = quadratic A v - quadratic B v := by
  simp [quadratic, Matrix.sub_mulVec, dotProduct_sub]

theorem quadratic_smul {ι : Type*} [Fintype ι] (s : ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (s • A) v = s * quadratic A v := by
  simp [quadratic, Matrix.smul_mulVec, dotProduct_smul]

theorem quadratic_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    quadratic (1 : Matrix ι ι ℂ) v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [quadratic, Matrix.one_mulVec, dotProduct, Complex.ofReal_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem C_mulVec_apply (v : Index → ℂ) (a : Index) :
    (C *ᵥ v) a = if a.1 = a.2 then ∑ j : Fin 4, cycle a.1 j * v (j, j) else 0 := by
  change (∑ b : Index, C a b * v b) = _
  rw [Fintype.sum_prod_type]
  by_cases ha : a.1 = a.2
  · rw [ite_eq_left ha]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp [C, ha]
    · intro k _ hkj
      simp [C, ha, Ne.symm hkj]
    · simp
  · simp [C, ha]

theorem quadratic_C_diagonal (v : Index → ℂ) :
    quadratic C v = ∑ i : Fin 4, star (v (i, i)) *
      ∑ j : Fin 4, cycle i j * v (j, j) := by
  simp only [quadratic, dotProduct, Pi.star_apply, Fintype.sum_prod_type, C_mulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private theorem cycle_norm_sum_le (z : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, star (z i) * ∑ j : Fin 4, cycle i j * z j‖ ≤
      2 * (‖z 0‖ + ‖z 2‖) * (‖z 1‖ + ‖z 3‖) := by
  calc
    _ ≤ ∑ i : Fin 4, ‖z i‖ * ∑ j : Fin 4, ‖cycle i j‖ * ‖z j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      rw [norm_mul, norm_star]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin 4))
        (fun j => cycle i j * z j)
    _ = _ := by
      norm_num [Fin.sum_univ_four, cycle, h_norm, norm_star]
      ring

theorem norm_quadratic_C_prodVec_le (x y : Fin 4 → ℂ) :
    ‖quadratic C (prodVec x y)‖ ≤
      (∑ i : Fin 4, ‖x i‖ ^ 2) * (∑ j : Fin 4, ‖y j‖ ^ 2) / 2 := by
  rw [quadratic_C_diagonal]
  let z : Fin 4 → ℂ := fun i => x i * y i
  have hsum : (∑ i : Fin 4, ‖z i‖) = (‖z 0‖ + ‖z 2‖) + (‖z 1‖ + ‖z 3‖) := by
    rw [Fin.sum_univ_four]
    ring
  have hcs : (∑ i : Fin 4, ‖z i‖) ^ 2 ≤
      (∑ i : Fin 4, ‖x i‖ ^ 2) * (∑ j : Fin 4, ‖y j‖ ^ 2) := by
    simpa only [z, norm_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  calc
    _ ≤ 2 * (‖z 0‖ + ‖z 2‖) * (‖z 1‖ + ‖z 3‖) := cycle_norm_sum_le z
    _ ≤ (∑ i : Fin 4, ‖z i‖) ^ 2 / 2 := by
      rw [hsum]
      nlinarith [sq_nonneg ((‖z 0‖ + ‖z 2‖) - (‖z 1‖ + ‖z 3‖))]
    _ ≤ _ := div_le_div_of_nonneg_right hcs (by norm_num)

theorem quadratic_one_prodVec (x y : Fin 4 → ℂ) :
    quadratic (1 : Operator) (prodVec x y) =
      (((∑ i : Fin 4, ‖x i‖ ^ 2) * (∑ j : Fin 4, ‖y j‖ ^ 2) : ℝ) : ℂ) := by
  rw [quadratic_one]
  congr 1
  simp_rw [Fintype.sum_prod_type, prodVec, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

theorem W_prod_nonneg (s : ℝ) (hs : |s| ≤ 1) (x y : Fin 4 → ℂ) :
    0 ≤ (quadratic (W s) (prodVec x y)).re := by
  rw [W, quadratic_sub, quadratic_smul, quadratic_smul, quadratic_one_prodVec, Complex.sub_re]
  have habs : |(quadratic C (prodVec x y)).re| ≤
      (∑ i : Fin 4, ‖x i‖ ^ 2) * (∑ j : Fin 4, ‖y j‖ ^ 2) / 2 :=
    (Complex.abs_re_le_norm _).trans (norm_quadratic_C_prodVec_le x y)
  have hle : s * (quadratic C (prodVec x y)).re ≤
      (∑ i : Fin 4, ‖x i‖ ^ 2) * (∑ j : Fin 4, ‖y j‖ ^ 2) / 2 := by
    calc
      _ ≤ |s * (quadratic C (prodVec x y)).re| := le_abs_self _
      _ ≤ 1 * |(quadratic C (prodVec x y)).re| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using habs
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hre (t : ℝ) (z : ℂ) : ((t : ℂ) * z).re = t * z.re := by
    simp [Complex.mul_re]
  rw [hhalf, hre, hre, Complex.ofReal_re]
  exact sub_nonneg.mpr (by linarith)

/-- A vector supported on the endpoints of the edge from 0 to 1. -/
noncomputable def witnessVec (s : ℝ) (a : Index) : ℂ :=
  if a = (0, 0) then 1 else if a = (1, 1) then (s : ℂ) * star h else 0

private theorem witnessVec_norm_sum (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (∑ a : Index, ‖witnessVec s a‖ ^ 2) = 2 := by
  rcases hs with rfl | rfl <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, witnessVec, norm_star, h_norm]

private theorem star_h_mul_h : star h * h = 1 := by
  apply Complex.ext <;>
    norm_num [h, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.normSq_ofNat]

private theorem quadratic_C_witnessVec (s : ℝ) (hs : s = 1 ∨ s = -1) :
    quadratic C (witnessVec s) = 2 * (s : ℂ) := by
  have hh : h * starRingEnd ℂ h = 1 := by
    change h * star h = 1
    rw [mul_comm, star_h_mul_h]
  rw [quadratic_C_diagonal]
  rcases hs with rfl | rfl <;>
    norm_num [Fin.sum_univ_four, witnessVec, cycle, hh]

private theorem quadratic_W_witnessVec (s : ℝ) (hs : s = 1 ∨ s = -1) :
    quadratic (W s) (witnessVec s) = -1 := by
  rw [W, quadratic_sub, quadratic_smul, quadratic_smul, quadratic_one, witnessVec_norm_sum s hs,
    quadratic_C_witnessVec s hs]
  rcases hs with rfl | rfl <;> norm_num

theorem trace_mul_vecMulVec_self_star {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * Matrix.vecMulVec v (star v)).trace = quadratic A v := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

/-- Both signs detect a trace-one positive semidefinite matrix with expectation -1/2. -/
theorem W_detects (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ ρ : Operator, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ((W s) * ρ).trace.re = -(1 / 2 : ℝ) := by
  let v := witnessVec s
  let P := Matrix.vecMulVec v (star v)
  let ρ : Operator := (1 / 2 : ℂ) • P
  refine ⟨ρ, (Matrix.posSemidef_vecMulVec_self_star v).smul ?_, ?_, ?_⟩
  · have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hh]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · have htrace : P.trace = 2 := by
      dsimp only [P]
      rw [Matrix.trace_vecMulVec, dotProduct_comm]
      have hnorm := quadratic_one (witnessVec s)
      rw [witnessVec_norm_sum s hs] at hnorm
      simpa only [quadratic, Matrix.one_mulVec, Complex.ofReal_ofNat] using hnorm
    dsimp only [ρ]
    rw [Matrix.trace_smul, htrace]
    norm_num
  · dsimp only [ρ, P, v]
    rw [mul_smul_comm, Matrix.trace_smul, trace_mul_vecMulVec_self_star, quadratic_W_witnessVec s hs]
    norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.normSq_ofNat]

end TwoAOneF
