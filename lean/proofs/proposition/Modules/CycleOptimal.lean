import TorusProjection
import CycleZero
import CycleBell
import SpanningCriterion

open Matrix
open scoped ComplexOrder

namespace TwoAOneF

private theorem fourth_phase_ne_one (s : ℝ) (hs : s^2 = 1) :
    ((s : ℂ) * star h)^4 ≠ 1 := by
  intro he
  have hp : (s : ℂ)^2 = 1 := by exact_mod_cast hs
  have hfour : (s : ℂ)^4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hp, one_pow]
  rw [mul_pow, hfour, one_mul] at he
  have hre := congrArg Complex.re he
  norm_num [h, Complex.star_def, Complex.div_re, Complex.div_im, Complex.mul_re,
    Complex.mul_im, Complex.normSq_ofNat, pow_succ] at hre

private theorem cycle_annihilator (α : ℂ) (hα : α^4 ≠ 1) (f : Fin 4 → ℂ)
    (hf : ∀ i, f i + α * f (i+1) = 0) (i : Fin 4) : f i = 0 := by
  have hstep (k : Fin 4) : f k = (-α) * f (k+1) := by
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (hf k)
  have hw : i+1+1+1+1 = i := by fin_cases i <;> decide
  have he : f i = α^4 * f i := by
    calc
      f i = (-α) * f (i+1) := hstep i
      _ = (-α)^2 * f (i+1+1) := by rw [hstep (i+1)]; ring
      _ = (-α)^3 * f (i+1+1+1) := by rw [hstep (i+1+1)]; ring
      _ = α^4 * f i := by rw [hstep (i+1+1+1), hw]; ring
  have hz : (α^4 - 1) * f i = 0 := by rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hα)

private theorem annihilate_off_diag (s : ℝ) (hs : s^2 = 1) (P : Operator)
    (hz : ∀ x y, (quadratic (W s) (prodVec x y)).re = 0 → P *ᵥ prodVec x y = 0)
    {i j : Fin 4} (hij : i ≠ j) (a : Index) : P a (i,j) = 0 := by
  obtain ⟨x,y,hzero,hne⟩ := exists_product_zero_off_diagonal s hs i j hij
  apply offDiag_column_eq_zero P (prodVec x y) hij _ hne a
  intro u hu
  have he : torusTwist u (prodVec x y) =
      prodVec (fun k => u k * x k) (fun k => star (u k) * y k) := by
    funext b
    simp only [torusTwist, prodVec]
    ring
  rw [he]
  apply hz
  rw [quadratic_torus _ (W_torusCovariant s) _ hu, hzero, Complex.zero_re]

theorem product_zeros_annihilate (s : ℝ) (hs : s^2 = 1) (P : Operator)
    (hz : ∀ x y, (quadratic (W s) (prodVec x y)).re = 0 → P *ᵥ prodVec x y = 0) :
    P = 0 := by
  have hoff {i j : Fin 4} (hij : i ≠ j) (a : Index) : P a (i,j) = 0 :=
    annihilate_off_diag s hs P hz hij a
  ext a ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    have hedge (k : Fin 4) :
        P a (k,k) + ((s : ℂ) * star h) * P a (k+1,k+1) = 0 := by
      let v := prodVec (edgeX k) (edgeY s k)
      have hv := congrFun (hz _ _ (by rw [edge_product_zero s hs k, Complex.zero_re])) a
      change (∑ b : Index, P a b * v b) = 0 at hv
      have hsplit : (∑ b : Index, P a b * v b) = ∑ t : Fin 4, P a (t,t) * v (t,t) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_eq_single t
        · intro l hl hne
          rw [hoff (Ne.symm hne), zero_mul]
        · simp
      have hne : k+1 ≠ k := by fin_cases k <;> decide
      have hvk := edge_diagonal s k
      have hpart : (∑ t : Fin 4, P a (t,t) * v (t,t)) =
          P a (k,k) + P a (k+1,k+1) * ((s : ℂ) * star h) := by
        have ht (t : Fin 4) : P a (t,t) * v (t,t) =
            (if t = k then P a (k,k) else 0) +
              (if t = k+1 then P a (k+1,k+1) * ((s : ℂ) * star h) else 0) := by
          by_cases h₁ : t = k
          · subst t
            simp [v, hvk.1, hne.symm]
          by_cases h₂ : t = k+1
          · subst t
            simp [v, hvk.2, hne]
          obtain ⟨hx,hy⟩ := edge_support s k t h₁ h₂
          simp [v, prodVec, h₁, h₂, hx]
        simp_rw [ht, Finset.sum_add_distrib]
        simp
      rw [hsplit, hpart, mul_comm (P a (k+1,k+1))] at hv
      exact hv
    exact cycle_annihilator _ (fourth_phase_ne_one s hs) (fun k => P a (k,k)) hedge i
  · exact hoff hij a

theorem W_subtraction_obstruction (s : ℝ) (hs : s^2 = 1) (ε : ℝ) (P : Operator)
    (hε : 0 < ε) (hP : P.PosSemidef) (hn : P ≠ 0) :
    ¬ ∀ x y, 0 ≤ (quadratic (W s - (ε : ℂ) • P) (prodVec x y)).re := by
  intro hb
  refine FourBFour.subtraction_obstruction_of_product_zeros (W s)
    (fun xy : (Fin 4 → ℂ) × (Fin 4 → ℂ) => prodVec xy.1 xy.2)
    ?_ ε hε P hP hn (fun xy => hb xy.1 xy.2)
  intro Q hQ
  exact product_zeros_annihilate s hs Q (fun x y h => hQ (x,y) h)

end TwoAOneF
