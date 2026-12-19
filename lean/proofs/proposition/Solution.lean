import Target
import CycleOptimal

open Matrix TwoAOneF
open scoped ComplexOrder

theorem TwoAOneF.psd_iff_frozen (P : Operator) :
    P.PosSemidef ↔ Pᴴ = P ∧ ∀ v : Index → ℂ, 0 ≤ (quadratic P v).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hP, hp⟩
    exact ⟨hP, fun v => (Complex.nonneg_iff.mp (hp v)).1⟩
  · rintro ⟨hP, hp⟩
    have hHerm : P.IsHermitian := hP
    exact ⟨hHerm, fun v => Complex.nonneg_iff.mpr
      ⟨hp v, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩⟩

theorem TwoAOneF.optimal_for_sign (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (W s)ᴴ = W s ∧ (∀ x y : Fin 4 → ℂ, 0 ≤ (quadratic (W s) (prodVec x y)).re) ∧
      (∃ ρ : Operator,
        (ρᴴ = ρ ∧ ∀ v : Index → ℂ, 0 ≤ (quadratic ρ v).re) ∧
          ρ.trace = 1 ∧ (W s * ρ).trace.re < 0) ∧
      ∀ (ε : ℝ) (P : Operator), 0 < ε →
        (Pᴴ = P ∧ ∀ v : Index → ℂ, 0 ≤ (quadratic P v).re) → P ≠ 0 →
        ¬ ∀ x y : Fin 4 → ℂ, 0 ≤ (quadratic (W s - (ε : ℂ) • P) (prodVec x y)).re := by
  have habs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s^2 = 1 := sq_eq_one_iff.mpr hs
  refine ⟨W_isHermitian s, W_prod_nonneg s habs, ?_, ?_⟩
  · obtain ⟨ρ, hp, ht, hn⟩ := W_detects s hs
    refine ⟨ρ, (psd_iff_frozen ρ).mp hp, ht, ?_⟩
    rw [hn]
    norm_num
  · intro ε P hε hp hn
    exact W_subtraction_obstruction s hs2 ε P hε ((psd_iff_frozen P).mpr hp) hn

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, by decide, 1, W 1, W (-1), by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using W_pair_sum
  · exact optimal_for_sign 1 (Or.inl rfl)
  · exact optimal_for_sign (-1) (Or.inr rfl)
  · exact W_bellDiagonal 1
  · exact W_bellDiagonal (-1)
  · exact W_torusCovariant 1
  · exact W_torusCovariant (-1)
