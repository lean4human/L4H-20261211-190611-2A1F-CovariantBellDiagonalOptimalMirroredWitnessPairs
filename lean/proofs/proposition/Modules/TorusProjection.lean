import CycleWitness

open Matrix

namespace TwoAOneF

private def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

private def atIndex (k : Fin 4) (p : ℂ) (j : Fin 4) : ℂ :=
  if j = k then p else 1

def torusTwist (u : Fin 4 → ℂ) (v : Index → ℂ) : Index → ℂ :=
  fun a => (u a.1 * star (u a.2)) * v a

private def rowSum (k : Fin 4) (v : Index → ℂ) : Index → ℂ :=
  ∑ l : Fin 4, star (phase l) • torusTwist (atIndex k (phase l)) v

private def colSum (k : Fin 4) (v : Index → ℂ) : Index → ℂ :=
  ∑ l : Fin 4, phase l • torusTwist (atIndex k (phase l)) v

private theorem phase_unit (l : Fin 4) : phase l * star (phase l) = 1 := by
  fin_cases l <;> norm_num [phase, Complex.I_sq]

private theorem atIndex_unit (k : Fin 4) (l : Fin 4) (j : Fin 4) :
    atIndex k (phase l) j * star (atIndex k (phase l) j) = 1 := by
  by_cases hj : j = k
  · simpa [atIndex, hj] using phase_unit l
  · simp [atIndex, hj]

private theorem rowSum_apply (k : Fin 4) (v : Index → ℂ) (a : Index) :
    rowSum k v a = if a.1 = k ∧ a.2 ≠ k then 4 * v a else 0 := by
  by_cases hx : a.1 = k <;> by_cases hy : a.2 = k <;>
    simp [rowSum, Finset.sum_apply, torusTwist, atIndex, hx, hy,
      Fin.sum_univ_four, phase, ← mul_assoc]
  all_goals ring

private theorem colSum_apply (k : Fin 4) (v : Index → ℂ) (a : Index) :
    colSum k v a = if a.2 = k ∧ a.1 ≠ k then 4 * v a else 0 := by
  by_cases hx : a.1 = k <;> by_cases hy : a.2 = k <;>
    simp [colSum, Finset.sum_apply, torusTwist, atIndex, hx, hy,
      Fin.sum_univ_four, phase, ← mul_assoc]
  all_goals ring

private theorem torusTwist_rowSum (u : Fin 4 → ℂ) (i : Fin 4) (v : Index → ℂ) :
    torusTwist u (rowSum i v) =
      ∑ l : Fin 4, star (phase l) • torusTwist
        (fun j => u j * atIndex i (phase l) j) v := by
  funext a
  simp only [torusTwist, rowSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, star_mul']
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Two one-coordinate phase sums extract a single ordered off-diagonal column. -/
theorem offDiag_column_eq_zero (P : Operator) (v : Index → ℂ) {i j : Fin 4} (hij : i ≠ j)
    (hTw : ∀ u : Fin 4 → ℂ, (∀ k, u k * star (u k) = 1) →
      P *ᵥ torusTwist u v = 0) (hv : v (i,j) ≠ 0) (a : Index) :
    P a (i,j) = 0 := by
  have hrow (u : Fin 4 → ℂ) (hu : ∀ k, u k * star (u k) = 1) :
      P *ᵥ torusTwist u (rowSum i v) = 0 := by
    rw [torusTwist_rowSum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
    refine Finset.sum_eq_zero ?_
    intro l hl
    rw [hTw]
    · exact smul_zero _
    · intro k
      rw [star_mul']
      calc
        _ = (u k * star (u k)) *
            (atIndex i (phase l) k * star (atIndex i (phase l) k)) := by ring
        _ = 1 := by rw [hu, atIndex_unit, one_mul]
  have hc : P *ᵥ colSum j (rowSum i v) = 0 := by
    rw [colSum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
    refine Finset.sum_eq_zero ?_
    intro l hl
    rw [hrow _ (atIndex_unit j l), smul_zero]
  have hvec : colSum j (rowSum i v) = (16 * v (i,j)) • Pi.single (i,j) (1 : ℂ) := by
    ext ⟨k,l⟩
    rw [colSum_apply, rowSum_apply]
    by_cases hk : k = i <;> by_cases hl : l = j
    · subst k
      subst l
      simp [hij, Ne.symm hij]
      ring
    · simp [hk, hl]
    · by_cases hp : k = j <;> simp [hp, hk, hl, Ne.symm hij]
    · simp [hk, hl]
  rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_single] at hc
  have ha := congrFun hc a
  change (16 * v (i,j)) * (P a (i,j) * 1) = 0 at ha
  have hn : 16 * v (i,j) ≠ 0 := mul_ne_zero (by norm_num) hv
  simpa only [mul_one] using (mul_eq_zero.mp ha).resolve_left hn

end TwoAOneF
