import Mathlib

open Matrix
open scoped BigOperators

namespace TwoAOneF

abbrev BellIndex := Fin 4 × Fin 4

noncomputable def bellRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (4 : ℂ))

theorem bellRoot_eq_I : bellRoot = Complex.I := by
  rw [bellRoot, show (2 * (Real.pi : ℂ) * Complex.I / 4) =
      (Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

/-- The unnormalized Bell vectors with the same exponent and shift as the target. -/
noncomputable def bellVector4 (m k : Fin 4) (a : BellIndex) : ℂ :=
  if a.2.val = (a.1.val + k.val) % 4 then bellRoot ^ (m.val * a.1.val) else 0

noncomputable def bellExpansion (coeff : Fin 4 → Fin 4 → ℝ) : Matrix BellIndex BellIndex ℂ :=
  fun a b => ∑ m : Fin 4, ∑ k : Fin 4,
     (coeff m k : ℂ) * bellVector4 m k a * star (bellVector4 m k b) / 4

private def shift (a : BellIndex) : Fin 4 := a.2 - a.1

private theorem bellVector_shift (m k : Fin 4) (a : BellIndex) :
    bellVector4 m k a = if k = shift a then Complex.I ^ (m.val * a.1.val) else 0 := by
  have hh : (a.2.val = (a.1.val + k.val) % 4) ↔ k = shift a := by
    obtain ⟨i,j⟩ := a
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  simp only [bellVector4, bellRoot_eq_I, hh]

private theorem shift_zero_iff (a : BellIndex) : shift a = 0 ↔ a.1 = a.2 := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;> decide

private theorem fst_of_shift_eq {a b : BellIndex} (h : shift a = shift b) :
    a.1 = b.1 ↔ a = b := by
  refine ⟨fun hf => Prod.ext hf ?_, congrArg Prod.fst⟩
  have hh := congrArg (fun x : Fin 4 => x + a.1) h
  change (a.2 - a.1) + a.1 = (b.2 - b.1) + a.1 at hh
  rw [hf] at hh
  simpa only [sub_add_cancel] using hh

private theorem expansion_at_shift (coeff : Fin 4 → Fin 4 → ℝ) (a b : BellIndex) :
    bellExpansion coeff a b =
      if shift a = shift b then
        ∑ m : Fin 4, (coeff m (shift a) : ℂ) *
          (Complex.I ^ (m.val * a.1.val)) * star (Complex.I ^ (m.val * b.1.val)) / 4
      else 0 := by
  unfold bellExpansion
  simp_rw [bellVector_shift, mul_ite, mul_zero, ite_mul, zero_mul,
    apply_ite star, star_zero, ite_div, zero_div]
  by_cases heq : shift a = shift b
  · simp [heq]
  · rw [ite_eq_right heq]
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hka : k = shift a
    · simp [hka, heq]
    · simp [hka]

private theorem plain_fourier (i j : Fin 4) :
    (∑ m : Fin 4, Complex.I ^ (m.val * i.val) * star (Complex.I ^ (m.val * j.val)) / 4) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_four, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq,
      Complex.star_def]

theorem bellExpansion_one : bellExpansion (fun _ _ => 1) = 1 := by
  ext a b
  rw [expansion_at_shift, Matrix.one_apply]
  by_cases hh : shift a = shift b
  · rw [ite_eq_left hh]
    simp only [Complex.ofReal_one, one_mul]
    rw [plain_fourier]
    simp only [fst_of_shift_eq hh]
  · rw [ite_eq_right hh, ite_eq_right (fun eq => hh (congrArg shift eq))]

noncomputable def cycleEigenvalue (m : Fin 4) : ℝ :=
  ![6/5, -8/5, -6/5, 8/5] m

/-- The Fourier table for the directed four-cycle with phase (3+4i)/5. -/
theorem cycle_fourier (i j : Fin 4) :
    (∑ m : Fin 4, (cycleEigenvalue m : ℂ) *
      Complex.I ^ (m.val * i.val) * star (Complex.I ^ (m.val * j.val)) / 4) =
      if j = i + 1 then (3 + 4 * Complex.I) / 5 else
        if i = j + 1 then star ((3 + 4 * Complex.I) / 5) else 0 := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cycleEigenvalue, Fin.sum_univ_four, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq,
      Complex.star_def]

theorem bellExpansion_cycle_entry (a b : BellIndex) :
    bellExpansion (fun m k => if k = 0 then cycleEigenvalue m else 0) a b =
      if a.1 = a.2 ∧ b.1 = b.2 then
        if b.1 = a.1 + 1 then (3 + 4 * Complex.I) / 5 else
          if a.1 = b.1 + 1 then star ((3 + 4 * Complex.I) / 5) else 0
      else 0 := by
  rw [expansion_at_shift]
  by_cases hs : shift a = shift b
  · rw [ite_eq_left hs]
    by_cases hz : shift a = 0
    · have ha := (shift_zero_iff a).mp hz
      have hb := (shift_zero_iff b).mp (hs.symm.trans hz)
      simp only [hz, ite_true, ha, hb, and_self]
      exact cycle_fourier _ _
    · have hn : ¬ (a.1 = a.2 ∧ b.1 = b.2) := fun h => hz ((shift_zero_iff a).mpr h.1)
      simp [hz, hn]
  · have hn : ¬ (a.1 = a.2 ∧ b.1 = b.2) := fun h => hs
      (((shift_zero_iff a).mpr h.1).trans ((shift_zero_iff b).mpr h.2).symm)
    simp [hs, hn]

theorem bellExpansion_linear (r s : ℝ) (f g : Fin 4 → Fin 4 → ℝ) :
    bellExpansion (fun m k => r * f m k + s * g m k) =
      (r : ℂ) • bellExpansion f + (s : ℂ) • bellExpansion g := by
  ext a b
  simp only [bellExpansion, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_add, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end TwoAOneF
