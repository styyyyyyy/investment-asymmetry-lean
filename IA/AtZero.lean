import IA.StaticDemand

/-! Right limits at zero precision and the wealth restriction in Corollary 3. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

theorem Phi_symmetry (z : ℝ) : Phi (-z) + Phi z = 1 := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have h := affine_tail 0 (-z) z (add_zero _)
  simp only [add_zero] at h
  unfold Phi at h ⊢
  rw [← h,intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem Phi_zero : Phi 0 = 1/2 := by
  have h := Phi_symmetry 0
  rw [neg_zero] at h
  linarith

theorem root_right (s : ℝ) : Tendsto (rootA s) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (rootA s) := by unfold rootA; fun_prop
  simpa [rootA] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem J_right_zero (s : ℝ) : Tendsto (Jpart s 0) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)/2)).div (root_right s) one_ne_zero
  have he : Jpart s 0 = (fun _ : ℝ => (1:ℝ)/2) / rootA s := by
    funext t
    change Jpart s 0 t = ((1:ℝ)/2) / rootA s t
    simp [Jpart,zArg,weight,Phi_zero]
  rw [he]
  rw [div_one] at h
  exact h

theorem J_right_negative {s m : ℝ} (hs : 0 < s) (hm : m < 0) :
    Tendsto (Jpart s m) (𝓝[>] 0) (𝓝 0) := by
  have he (q : ℝ) : Jpart s m q = weight s m/rootA s q - Jpart s (-m) q := by
    have hz : zArg s (-m) q = -zArg s m q := by simp only [zArg,neg_div]
    have hw : weight s (-m) = weight s m := by simp [weight]
    unfold Jpart
    rw [hz,hw,show Phi (-zArg s m q) = 1-Phi (zArg s m q) by
      linarith [Phi_symmetry (zArg s m q)]]
    ring
  have h := ((tendsto_const_nhds (x := weight s m)).div (root_right s) one_ne_zero).sub
    (J_right hs (neg_pos.mpr hm))
  have hw : weight s (-m) = weight s m := by simp [weight]
  rw [hw,div_one,sub_self] at h
  exact h.congr' (Eventually.of_forall (fun q => (he q).symm))

theorem slope_right_cases {s : ℝ} (hs : 0 < s) (m a : ℝ) :
    Tendsto (waitSlope s m a) (𝓝[>] 0)
      (𝓝 (a * avgLoss s m 0 - s *
        (if 0 < m then weight s m else if m = 0 then 1/2 else 0)/2)) := by
  have hj : Tendsto (Jpart s m) (𝓝[>] 0)
      (𝓝 (if 0 < m then weight s m else if m = 0 then 1/2 else 0)) := by
    split
    · exact J_right hs (by assumption)
    · split
      · subst m
        exact J_right_zero s
      · have hn : ¬ 0 < m := by assumption
        have hne : m ≠ 0 := by assumption
        exact J_right_negative hs (lt_of_le_of_ne (le_of_not_gt hn) hne)
  have hv : Tendsto (variance s) (𝓝[>] 0) (𝓝 s) := by
    have hc : ContinuousAt (variance s) 0 := by unfold variance; fun_prop (disch := simp)
    simpa [variance] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have he : Tendsto (fun x : ℝ => Real.exp (a*x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ => Real.exp (a*x)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hf : Tendsto (avgLoss s m) (𝓝[>] 0) (𝓝 (avgLoss s m 0)) :=
    (avgLoss_continuous hs m).continuousWithinAt.tendsto
  have h := he.mul (((tendsto_const_nhds (x := a)).mul hf).sub ((hv.mul hj).div_const 2))
  rw [one_mul] at h
  exact h

/-- With no fixed fee and an unfavorable prior, small positive purchases
are strictly dominated by zero. -/
theorem adverse_exclusion {s m a : ℝ} (hs : 0 < s) (hm : m < 0) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    totalLoss s m a 0 0 < totalLoss s m a 0 t := by
  have hl := slope_right_cases hs m a
  rw [if_neg hm.le.not_gt,if_neg hm.ne,mul_zero,zero_div,sub_zero] at hl
  have hp : 0 < a*avgLoss s m 0 := by rw [avgLoss_zero]; positivity
  have hpos : {x | 0 < waitSlope s m a x} ∈ 𝓝[>] (0:ℝ) := hl.eventually (Ioi_mem_nhds hp)
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  refine ⟨ε,hε,?_⟩
  intro t ht ht'
  have h : StrictMonoOn (waitLoss s m a) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) (wait_cont hs m a).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(wait_deriv hs hx.1 m a).deriv]
    exact he ⟨hx.1,hx.2.trans ht'⟩
  simpa [waitLoss,totalLoss,paidLoss,ht.ne'] using h ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht

/-- At m = 0, s = 1, q = 3, R = 2 and κ = -1, choose F = 0 and
c = log(10/9)/6. The gain is positive and increasing at γ = 1. -/
theorem negative_wealth_example :
    let c := Real.log (10/9)/6
    let v := fun γ : ℝ => gain (γ*2*(-1)) (γ*2*(c*3)) (avgLoss 1 0 0) (avgLoss 1 0 3)
    0 < c ∧ 0 < v 1 ∧ 0 < deriv v 1 := by
  intro c v
  have hc : 0 < Real.log (10/9) := Real.log_pos (by norm_num)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/9)
  have h0 : avgLoss 1 0 0 = 1 := by simp [avgLoss_zero]
  have hr : rootA 1 3 = 2 := by
    unfold rootA
    rw [show (1:ℝ)+1*3 = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have h3 : avgLoss 1 0 3 = 3/4 := by
    rw [avgLoss_closed (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 3)]
    norm_num [Hpart,Jpart,dArg,zArg,weight,hr,Phi_zero]
  have he : Real.exp (1*2*(c*3)) = 10/9 := by
    rw [show (1:ℝ)*2*(c*3) = Real.log (10/9) by unfold c; ring]
    exact Real.exp_log (by norm_num)
  have hv : v 1 = Real.exp 2/6 := by
    unfold v gain
    rw [he,h0,h3,show -((1:ℝ)*2*(-1)) = 2 by norm_num]
    ring
  refine ⟨div_pos hc (by norm_num),?_,?_⟩
  · rw [hv]
    positivity
  have hd := (risk_derivative 2 (-1) (c*3) 1 (avgLoss 1 0 0) (avgLoss 1 0 3)).deriv
  change deriv v 1 = -2*(-1)*v 1 + 2*(c*3)*(-Real.exp (1*2*(c*3)-1*2*(-1))*avgLoss 1 0 3) at hd
  rw [hd,hv,h3,sub_eq_add_neg (1*2*(c*3)) (1*2*(-1)),Real.exp_add,he,show -((1:ℝ)*2*(-1)) = 2 by norm_num]
  unfold c
  linarith [mul_le_mul_of_nonneg_right hl (Real.exp_pos 2).le,Real.exp_pos 2]

end IA
