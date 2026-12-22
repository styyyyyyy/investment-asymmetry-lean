import IA.Model

/-! The three-period tree. The counterexample in OA.1 uses rational estimates. -/
namespace IA

theorem beta_three (a b : ℝ) :
    a*(a+1)*(a+2)+3*a*(a+1)*b+3*a*b*(b+1)+b*(b+1)*(b+2)
    = (a+b)*(a+b+1)*(a+b+2) := by ring

theorem beta_two (a b : ℝ) :
    a*(a+1)+2*a*b+b*(b+1) = (a+b)*(a+b+1) := by ring

theorem tree_dominance {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z u d v e : ℝ) :
    max z (max (p*u+(1-p)*d) (p*v+(1-p)*e)) ≤
      max z (p*max u v + (1-p)*max d e) := by
  have hn := sub_nonneg.mpr hp'
  exact max_le_max le_rfl (max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hn))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)))

theorem tangent_numbers :
    let z : ℝ := 11/10
    86/100 < 1/(2*z^10) + z^2/3 + z^5/6 ∧
    0 < -5/(2*z^10) + z^2/3 + 5*z^5/12 ∧
    -5/(2*z^10) + z^2/3 + 5*z^5/12 < 12/100 ∧
    (3/4:ℝ)*(2/3)^5+3/8 < 48/100 := by norm_num

theorem tangent_lower {w t L D y : ℝ} (hw : 0 ≤ w) (ht : t < 1/5)
    (hl : 86/100 < L) (hd : 0 < D) (hd' : D < 12/100)
    (tangent : L+D*(w-t) ≤ y) : 83/100 < y := by
  linarith [mul_nonneg hd.le hw, mul_lt_mul_of_pos_left ht hd]

theorem discrete_strict {u v : ℝ} (hu : 83/100 ≤ u) (hv : v ≤ 48/100) :
    (101/100)^2*(2+v)/3 < min 1 ((101/100)*(1+u)/2) := by
  apply lt_min
  · linarith
  · linarith

end IA
