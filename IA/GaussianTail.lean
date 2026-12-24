import IA.AtZero

/-! Monotonicity and tail estimates for the normal CDF, and the limits of the
two factors H and J that enter the static value. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem phi_formula (x : ℝ) : phi x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) := by
  simp [phi, gaussianPDFReal_def]

theorem phi_le_one (x : ℝ) : phi x ≤ 1 := by
  rw [phi_formula]
  have h1 : (1:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have h2 : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  exact mul_le_one₀ h2 (Real.exp_pos _).le h3

theorem phi_deriv (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  have h : HasDerivAt (fun t : ℝ => -(t^2)/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg).div_const 2 using 1
    simp only [id_eq]
    norm_num
    ring
  have h2 := h.exp.const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  have he : phi = fun t => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t^2)/2) :=
    funext phi_formula
  rw [he]
  convert h2 using 1
  ring

theorem Phi_strictMono : StrictMono Phi := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Phi_deriv x).deriv]
  exact phi_pos x

theorem Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.mpr (fun x => (Phi_deriv x).continuousAt)

theorem Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by linarith [Phi_symmetry z]

theorem Phi_lt_one (z : ℝ) : Phi z < 1 := by linarith [Phi_symmetry z, Phi_pos (-z)]

theorem Phi_bot : Tendsto Phi atBot (𝓝 0) := by
  have h := (Phi_top.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr (fun z => ?_)
  change 1 - Phi (-z) = Phi z
  linarith [Phi_symmetry z]

theorem half_le_Phi {z : ℝ} (hz : 0 ≤ z) : 1/2 ≤ Phi z := by
  rw [← Phi_zero]
  exact Phi_strictMono.monotone hz

/-- Mills' bound. -/
theorem mills {z : ℝ} (hz : 0 < z) : z*Phi (-z) < phi z := by
  let f := fun t : ℝ => phi t/t - Phi (-t)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (-(phi t/t^2)) t := by
    have h1 := (phi_deriv t).div (hasDerivAt_id t) ht.ne'
    have h2 : HasDerivAt (fun x => Phi (-x)) (phi (-t)*(-1)) t :=
      (Phi_deriv (-t)).comp t (hasDerivAt_neg t)
    convert h1.sub h2 using 1
    rw [reflected_density]
    simp only [id_eq]
    field_simp
    ring
  have hanti : StrictAntiOn f (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hd t ht).deriv]
      exact neg_lt_zero.mpr (div_pos (phi_pos t) (pow_pos ht 2))
  have hl : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => phi t/t) atTop (𝓝 0) := by
      apply squeeze_zero' (g := fun t : ℝ => t⁻¹)
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        exact (div_pos (phi_pos t) ht).le
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_pos.mpr ht).le (phi_le_one t)
      · exact tendsto_inv_atTop_zero
    have h2 : Tendsto (fun t : ℝ => Phi (-t)) atTop (𝓝 0) :=
      Phi_bot.comp tendsto_neg_atTop_atBot
    simpa using h1.sub h2
  have hnonneg (t : ℝ) (ht : 0 < t) : 0 ≤ f t := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hanti.antitoneOn ht (ht.trans_le hu) hu
  have hp : 0 < f z := (hnonneg (z+1) (by linarith)).trans_lt
    (hanti hz (show 0 < z+1 by linarith) (by linarith))
  have : Phi (-z) < phi z/z := sub_pos.mp hp
  rw [lt_div_iff₀ hz] at this
  linarith

theorem weight_pos (s m : ℝ) : 0 < weight s m := Real.exp_pos _

theorem Jpart_pos {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) : 0 < Jpart s m q :=
  div_pos (mul_pos (weight_pos s m) (Phi_pos _)) (root_pos hs hq)

theorem Hpart_pos {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) : 0 < Hpart s m q :=
  add_pos (Phi_pos _) (Jpart_pos hs hq m)

theorem avgLoss_nonneg (s m q : ℝ) : 0 ≤ avgLoss s m q :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem avgLoss_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    HasDerivAt (avgLoss s m) (-variance s q*Jpart s m q/2) q := by
  apply (H_deriv hs hq m).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with x hx
  exact avgLoss_closed hs hx m

/-- More information strictly lowers the gross loss, for every prior. -/
theorem avgLoss_strictAnti {s : ℝ} (hs : 0 < s) (m : ℝ) :
    StrictAntiOn (avgLoss s m) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (avgLoss_continuous hs m).continuousOn
  intro q hq
  rw [interior_Ici] at hq
  rw [(avgLoss_deriv hs hq m).deriv]
  have := mul_pos (variance_pos hs (le_of_lt hq)) (Jpart_pos hs hq m)
  linarith

/-- H(q) is at least H(0)/√(1+sq), for every prior mean. -/
theorem avgLoss_lower {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m : ℝ) :
    avgLoss s m 0 ≤ rootA s q*avgLoss s m q := by
  have hc : Continuous (fun x => rootA s x*avgLoss s m x) :=
    (show Continuous (rootA s) by unfold rootA; fun_prop).mul (avgLoss_continuous hs m)
  have hm : MonotoneOn (fun x => rootA s x*avgLoss s m x) (Ici 0) := by
    have hd (x : ℝ) (hx : 0 < x) := (root_deriv hs hx).mul (avgLoss_deriv hs hx m)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      have hr := root_pos hs hx'
      have he := (hd x hx').deriv
      change deriv (fun y => rootA s y*avgLoss s m y) x = _ at he
      rw [he,avgLoss_closed hs hx' m]
      have hv : rootA s x*variance s x = s/rootA s x := by
        unfold variance
        rw [← root_sq hs hx']
        field_simp
      have hi : s/(2*rootA s x)*Hpart s m x + rootA s x*(-variance s x*Jpart s m x/2) =
          s/(2*rootA s x)*Phi (dArg s m x) := by
        have : rootA s x*(-variance s x*Jpart s m x/2) =
          -(rootA s x*variance s x)*Jpart s m x/2 := by ring
        rw [this,hv,Hpart]
        field_simp
        ring
      rw [hi]
      exact mul_nonneg (by positivity) (Phi_pos _).le
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq) hq
  simpa [rootA] using h

theorem dArg_formula {s q : ℝ} (hq : 0 < q) (m : ℝ) :
    dArg s m q = -(m/s*Real.sqrt (1/q+s)) := by
  have hr := Real.sqrt_pos.mpr hq
  have h : Real.sqrt (1+s*q) = Real.sqrt (1/q+s)*Real.sqrt q := by
    rw [← Real.sqrt_mul' _ hq.le]
    congr 1
    field_simp
  unfold dArg zArg rootA
  rw [h]
  field_simp

/-- Gross loss under full information. -/
theorem avgLoss_top {s : ℝ} (hs : 0 < s) (m : ℝ) :
    Tendsto (avgLoss s m) atTop (𝓝 (Phi (-(m/Real.sqrt s)))) := by
  have hd : Tendsto (dArg s m) atTop (𝓝 (-(m/Real.sqrt s))) := by
    have h1 : Tendsto (fun q : ℝ => 1/q+s) atTop (𝓝 (0+s)) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const s
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul (m/s)
    have h3 := h2.neg
    have he : -(m/s*Real.sqrt (0+s)) = -(m/Real.sqrt s) := by
      rw [zero_add]
      have hp := Real.sqrt_pos.mpr hs
      have hq := Real.mul_self_sqrt hs.le
      congr 1
      rw [div_mul_eq_mul_div, div_eq_div_iff hs.ne' hp.ne', mul_assoc, hq]
    rw [he] at h3
    apply h3.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact (dArg_formula hq m).symm
  have hr : Tendsto (rootA s) atTop atTop := by
    unfold rootA
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hs))
  have hj : Tendsto (Jpart s m) atTop (𝓝 0) := by
    have hz : Tendsto (fun q => weight s m/rootA s q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr
    apply squeeze_zero' _ _ hz
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact (Jpart_pos hs hq m).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      unfold Jpart
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (weight_pos s m).le (Phi_lt_one _).le) (root_pos hs hq).le
  have h := ((Phi_cont.tendsto _).comp hd).add hj
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (avgLoss_closed hs hq m).symm

theorem avgLoss_above_limit {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m : ℝ) :
    Phi (-(m/Real.sqrt s)) < avgLoss s m q := by
  have h1 : Phi (-(m/Real.sqrt s)) ≤ avgLoss s m (q+1) := by
    apply le_of_tendsto (avgLoss_top hs m)
    filter_upwards [eventually_ge_atTop (q+1)] with t ht
    exact (avgLoss_strictAnti hs m).antitoneOn (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) ht
  exact h1.trans_lt (avgLoss_strictAnti hs m hq (mem_Ici.mpr (by linarith)) (by linarith))

/-- A more favorable prior lowers the gross loss weakly at every quantity. -/
theorem avgLoss_antitone_mean {s q : ℝ} (hs : 0 < s) : Antitone (fun m => avgLoss s m q) := by
  intro m n h
  have hi (r : ℝ) : Integrable (kernelLoss s r q) stdLaw :=
    (integrable_const (μ := stdLaw) (1:ℝ)).mono' (kernel_measurable s r q)
      (Eventually.of_forall (kernel_bound hs r q))
  apply integral_mono (hi n) (hi m)
  intro z
  have hv := variance_pos hs (le_max_right q 0)
  unfold kernelLoss
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (by linarith) le_rfl

/-- Closed form at the investment threshold. -/
theorem avgLoss_threshold {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    avgLoss s 0 q = (1+1/rootA s q)/2 := by
  rcases hq.eq_or_lt with h | h
  · subst h
    simp [avgLoss_zero,rootA]
  · rw [avgLoss_closed hs h]
    simp only [Hpart,Jpart,dArg,zArg,weight,zero_div,mul_zero,neg_zero,Phi_zero]
    norm_num
    ring

end IA
