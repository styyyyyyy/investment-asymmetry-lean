import IA.NormalCalculus
import IA.Comparison

/-! Proposition 2, the quadratic-cost analogue, and the static half of
Theorem 5(ii) on the positive-quantity branch. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem variance_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    HasDerivAt (variance s) (-(variance s q)^2) q := by
  have h : HasDerivAt (fun x => 1+s*x) s q := by
    simpa using ((hasDerivAt_id q).const_mul s).const_add 1
  have hp : 0 < 1+s*q := by positivity
  convert (hasDerivAt_const q s).div h hp.ne' using 1
  unfold variance
  rw [div_pow]
  ring

def slope (s m : ℝ) (D L : ℝ → ℝ) (x : ℝ) :=
  Real.exp (D x)*(variance s x * Jpart s m x / 2 - L x * Hpart s m x)

theorem slope_negative {s q m : ℝ} {D L : ℝ → ℝ}
    (hs : 0 < s) (hq : 0 < q) (hm : 0 ≤ m)
    (hd : HasDerivAt D (L q) q) {l : ℝ} (hl : HasDerivAt L l q) (hl0 : 0 ≤ l) :
    ∃ r : ℝ, HasDerivAt (slope s m D L) r q ∧ r < 0 := by
  have hv := variance_pos hs hq.le
  have hp := root_pos hs hq
  have hj : 0 < Jpart s m q := div_pos
    (mul_pos (Real.exp_pos _) (Phi_pos _)) hp
  have hjh : Jpart s m q ≤ Hpart s m q := le_add_of_nonneg_left (Phi_pos _).le
  have hjd := J_deriv hs hq m
  have hj' := normal_curvature_input hs hq hm
  rw [hjd.deriv] at hj'
  have h2 := j_to_curvature hv hj'
  have hc := curvature (L := L q) hv hj hjh hl0 h2
  have he := mul_pos (Real.exp_pos (D q)) hc
  have hdv := hd.exp.mul ((((variance_deriv hs hq).mul hjd).div_const 2).sub
    (hl.mul (H_deriv hs hq m)))
  refine ⟨_,hdv,?_⟩
  simp only [Pi.sub_apply, Pi.mul_apply]
  linarith only [he]

theorem slope_order {s m : ℝ} {D L : ℝ → ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (hd : ∀ q, 0 < q → HasDerivAt D (L q) q)
    (hl : ∀ q, 0 < q → ∃ l, HasDerivAt L l q ∧ 0 ≤ l) :
    StrictAntiOn (slope s m D L) (Ioi 0) := by
  have he (q : ℝ) (hq : 0 < q) :
      ∃ r : ℝ, HasDerivAt (slope s m D L) r q ∧ r < 0 := by
    obtain ⟨l,h,h0⟩ := hl q hq
    exact slope_negative hs hq hm (hd q hq) h h0
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro q hq
    obtain ⟨_,h,_⟩ := he q hq
    exact h.continuousAt.continuousWithinAt
  · intro q hq
    obtain ⟨_,h,hr⟩ := he q (interior_subset hq)
    rw [h.deriv]
    exact hr

theorem positive_quantity_concavity {s m : ℝ} {D L : ℝ → ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (K : ℝ)
    (hd : ∀ q, 0 < q → HasDerivAt D (L q) q)
    (hl : ∀ q, 0 < q → ∃ l, HasDerivAt L l q ∧ 0 ≤ l) :
    StrictConcaveOn ℝ (Ioi 0) (closedGain s m K D) := by
  have h := slope_order hs hm hd hl
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
  · intro x hx
    exact (closed_marginal hs hx m K (hd x hx)).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have h1 : 0 < x := interior_subset hx
    have h2 : 0 < y := interior_subset hy
    rw [(closed_marginal hs h1 m K (hd x h1)).deriv,
        (closed_marginal hs h2 m K (hd y h2)).deriv]
    exact h h1 h2 hxy

theorem quadratic_concavity {s m a : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (K b : ℝ) :
    StrictConcaveOn ℝ (Ioi 0) (closedGain s m K (fun x => b+a*x^2)) := by
  apply positive_quantity_concavity (L := fun x => 2*a*x) hs hm
  · intro q _
    convert (((hasDerivAt_id q).pow 2).const_mul a).const_add b using 1
    norm_num
    all_goals ring
  · intro q _
    refine ⟨2*a,?_,by positivity⟩
    simpa using (hasDerivAt_id q).const_mul (2*a)

theorem linear_cost_deriv (a b q : ℝ) :
    HasDerivAt (fun t => b+a*t) a q := by
  simpa using ((hasDerivAt_id q).const_mul a).const_add b

theorem linear_concavity {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (a K b : ℝ) :
    StrictConcaveOn ℝ (Ioi 0) (closedGain s m K (fun x => b+a*x)) := by
  exact positive_quantity_concavity (L := fun _ => a) hs hm K
    (fun q _ => linear_cost_deriv a b q) (fun q _ => ⟨0,hasDerivAt_const q a,le_rfl⟩)

/-- Global optimality over positive choices gives the FOC without assuming it. -/
theorem optimizer_below_test {s m a b K q u : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (hq : 0 < q) (hu : 0 < u)
    (opt : ∀ t, 0 < t → closedGain s m K (fun x => b+a*x) t ≤
      closedGain s m K (fun x => b+a*x) q)
    (sign : deriv (closedGain s m K (fun x => b+a*x)) u ≤ 0) : q ≤ u := by
  have he : IsLocalMax (closedGain s m K (fun x => b+a*x)) q := by
    filter_upwards [Ioi_mem_nhds hq] with t ht
    exact opt t ht
  have hz := he.hasDerivAt_eq_zero (closed_marginal hs hq m K (linear_cost_deriv a b q))
  rw [(closed_marginal hs hu m K (linear_cost_deriv a b u)).deriv] at sign
  have hd := slope_order (D := fun x => b+a*x) (L := fun _ => a) hs hm
    (fun t _ => linear_cost_deriv a b t) (fun t _ => ⟨0,hasDerivAt_const t a,le_rfl⟩)
  exact static_cut hd hq hu hz sign

end IA
