import IA.StaticShape

/-! Proposition 3, the certainty-equivalent limit and Theorem 2. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem weight_deriv {s : ℝ} (hs : 0 < s) (m : ℝ) :
    HasDerivAt (weight s) (-(m/s)*weight s m) m := by
  have h : HasDerivAt (fun x : ℝ => -(x^2)/(2*s)) (-(m/s)) m := by
    convert (((hasDerivAt_id m).pow 2).neg).div_const (2*s) using 1
    simp only [id_eq]
    field_simp
    norm_num
    ring
  convert h.exp using 1
  unfold weight
  ring

/-- Slope of the gross loss in the prior excess mean. -/
def meanSlope (s q m : ℝ) : ℝ :=
  -(m/s*Jpart s m q + Real.sqrt q/rootA s q*(weight s m*phi (zArg s m q)))

theorem Hpart_mean_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    HasDerivAt (fun x => Hpart s x q) (meanSlope s q m) m := by
  have hr := root_pos hs hq
  have hr2 := root_sq hs hq
  have hsq := Real.sqrt_pos.mpr hq
  have hsq2 := Real.sq_sqrt hq.le
  have hz : HasDerivAt (fun x => zArg s x q) (1/(s*Real.sqrt q)) m := by
    have h := ((hasDerivAt_id m).div_const s).div_const (Real.sqrt q)
    convert h using 1
    field_simp
  have hd : HasDerivAt (fun x => dArg s x q) (-(rootA s q*(1/(s*Real.sqrt q)))) m :=
    (hz.const_mul (rootA s q)).neg
  have h1 := (Phi_deriv (dArg s m q)).comp m hd
  have h2 := ((weight_deriv hs m).mul ((Phi_deriv (zArg s m q)).comp m hz)).div_const (rootA s q)
  have h := h1.add h2
  convert h using 1
  rw [density_cancel hs hq m]
  unfold meanSlope Jpart
  simp only [Function.comp_apply]
  generalize weight s m = w
  generalize phi (zArg s m q) = p
  generalize Phi (zArg s m q) = P
  have key : Real.sqrt q/rootA s q =
      rootA s q*(1/(s*Real.sqrt q)) - 1/(s*Real.sqrt q)/rootA s q := by
    field_simp
    rw [hr2,hsq2]
    ring
  rw [key]
  ring

theorem meanSlope_negative {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    meanSlope s q m < 0 := by
  have hr := root_pos hs hq
  have hsq := Real.sqrt_pos.mpr hq
  have hw := weight_pos s m
  have hp := phi_pos (zArg s m q)
  unfold meanSlope
  rw [neg_lt_zero]
  rcases le_or_gt 0 m with h | h
  · have h1 : 0 ≤ m/s*Jpart s m q := mul_nonneg (by positivity) (Jpart_pos hs hq m).le
    have h2 : 0 < Real.sqrt q/rootA s q*(weight s m*phi (zArg s m q)) := by positivity
    linarith
  · have hz : 0 < -zArg s m q := by
      unfold zArg
      have : m/s < 0 := div_neg_of_neg_of_pos h hs
      linarith [div_neg_of_neg_of_pos this hsq]
    have hm := mills hz
    rw [neg_neg,reflected_density] at hm
    have he : m/s*Jpart s m q + Real.sqrt q/rootA s q*(weight s m*phi (zArg s m q)) =
        weight s m*Real.sqrt q/rootA s q*
          (phi (zArg s m q) - (-zArg s m q)*Phi (zArg s m q)) := by
      have hms : m/s = zArg s m q*Real.sqrt q := by unfold zArg; field_simp
      unfold Jpart
      rw [hms]
      ring
    rw [he]
    exact mul_pos (by positivity) (sub_pos.mpr hm)

theorem avgLoss_mean_strictAnti {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    StrictAnti (fun m => avgLoss s m q) := by
  have he : (fun m => avgLoss s m q) = fun m => Hpart s m q :=
    funext (fun m => avgLoss_closed hs hq m)
  rw [he]
  apply strictAnti_of_deriv_neg
  intro m
  rw [(Hpart_mean_deriv hs hq m).deriv]
  exact meanSlope_negative hs hq m

/-- Proposition 3(ii). Strict increase over all priors up to the threshold. -/
theorem value_rises_low {E s q : ℝ} (hE : 0 < E) (hs : 0 < s) (hq : 0 < q) (a b : ℝ) :
    StrictMonoOn (fun m => infoValue E s m a b q) (Iic 0) := by
  intro m hm n hn h
  have h0 (x : ℝ) (hx : x ∈ Iic (0:ℝ)) : avgLoss s x 0 = 1 := by
    simp [avgLoss_zero,max_eq_right (mem_Iic.mp hx)]
  have h1 := mul_lt_mul_of_pos_left (avgLoss_mean_strictAnti hs hq h) (Real.exp_pos (b+a*q))
  simp only [infoValue,totalLoss,if_neg hq.ne',paidLoss,h0 m hm,h0 n hn]
  exact mul_lt_mul_of_pos_left (by linarith) hE

theorem value_mean_deriv {s q m : ℝ} (hs : 0 < s) (hq : 0 < q) (hm : 0 < m) (E a b : ℝ) :
    HasDerivAt (fun x => infoValue E s x a b q)
      (E*(-(m/s)*weight s m - Real.exp (b+a*q)*meanSlope s q m)) m := by
  have h := ((weight_deriv hs m).sub
    ((Hpart_mean_deriv hs hq m).const_mul (Real.exp (b+a*q)))).const_mul E
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hm] with x hx
  have hx' : 0 < x := hx
  simp only [infoValue,totalLoss,if_neg hq.ne',paidLoss,avgLoss_closed hs hq x,avgLoss_zero,
    max_eq_left hx'.le,weight,neg_div,Pi.sub_apply]

/-- Proposition 3(i), with an explicit region. The hypothesis is only that the
quantity has positive value at one prior mean. -/
theorem value_falls_high {E s q a b : ℝ} (hE : 0 < E) (hs : 0 < s) (hq : 0 < q)
    (h : ∃ m : ℝ, 0 < infoValue E s m a b q) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun m => infoValue E s m a b q) (Ioi M) := by
  have hr := root_pos hs hq
  have hsq := Real.sqrt_pos.mpr hq
  obtain ⟨n,hn⟩ := h
  let C := Real.exp (b+a*q)
  have hC : 0 < C := Real.exp_pos _
  have hrC : C < rootA s q := by
    have h1 := (infoValue_pos hE hq s n a b).mp hn
    have h2 := avgLoss_lower hs hq.le n
    have h3 := avgLoss_pos' hs hq.le n
    exact lt_of_mul_lt_mul_right (h1.trans_le h2) h3.le
  have hk : 0 < 1-C/rootA s q := by
    rw [sub_pos,div_lt_one hr]
    exact hrC
  let M := C*(Real.sqrt q/rootA s q)/(1-C/rootA s q)*s
  have hM : 0 < M := by positivity
  refine ⟨M,hM,?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioi M)
  · intro m hm
    exact (value_mean_deriv hs hq (hM.trans hm) E a b).continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Ioi] at hm
    have hm0 : 0 < m := hM.trans hm
    rw [(value_mean_deriv hs hq hm0 E a b).deriv]
    apply mul_neg_of_pos_of_neg hE
    have hw := weight_pos s m
    have hP := (Phi_lt_one (zArg s m q)).le
    have hp := phi_le_one (zArg s m q)
    have he : -(m/s)*weight s m - Real.exp (b+a*q)*meanSlope s q m =
        weight s m*(-(m/s) + C*(m/s*(Phi (zArg s m q)/rootA s q) +
          Real.sqrt q/rootA s q*phi (zArg s m q))) := by
      unfold meanSlope Jpart
      change _ - C*_ = _
      ring
    rw [he]
    apply mul_neg_of_pos_of_neg hw
    have h1 : m/s*(Phi (zArg s m q)/rootA s q) ≤ m/s*(1/rootA s q) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP hr.le) (by positivity)
    have h2 : Real.sqrt q/rootA s q*phi (zArg s m q) ≤ Real.sqrt q/rootA s q :=
      mul_le_of_le_one_right (by positivity) hp
    have h3 : C*(Real.sqrt q/rootA s q) < m/s*(1-C/rootA s q) := by
      rw [← div_lt_iff₀ hk,lt_div_iff₀ hs]
      exact hm
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
    have h5 : C*(m/s*(1/rootA s q)+Real.sqrt q/rootA s q) =
        m/s*(C/rootA s q)+C*(Real.sqrt q/rootA s q) := by ring
    rw [h5] at h4
    linarith

theorem weight_top {s : ℝ} (hs : 0 < s) : Tendsto (weight s) atTop (𝓝 0) := by
  unfold weight
  apply Real.tendsto_exp_atBot.comp
  have h : Tendsto (fun m : ℝ => m^2/(2*s)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const (by positivity)
  exact (tendsto_neg_atTop_atBot.comp h).congr (fun m => (neg_div _ _).symm)

theorem zArg_top {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun m => zArg s m q) atTop atTop :=
  (tendsto_id.atTop_div_const hs).atTop_div_const (Real.sqrt_pos.mpr hq)

theorem dArg_mean_bot {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun m => dArg s m q) atTop atBot :=
  tendsto_neg_atTop_atBot.comp ((zArg_top hs hq).const_mul_atTop (root_pos hs hq))

theorem Jpart_mean_top {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun m => Jpart s m q) atTop (𝓝 0) := by
  have h := ((weight_top hs).mul (Phi_top.comp (zArg_top hs hq))).div_const (rootA s q)
  simpa [Jpart] using h

theorem Hpart_mean_top {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun m => Hpart s m q) atTop (𝓝 0) := by
  simpa [Hpart] using (Phi_bot.comp (dArg_mean_bot hs hq)).add (Jpart_mean_top hs hq)

theorem avgLoss_zero_top {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m => avgLoss s m 0) atTop (𝓝 0) := by
  apply (weight_top hs).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
  rw [avgLoss_zero,max_eq_left hm,weight,neg_div]

/-- Proposition 3(iii). -/
theorem value_vanishes_high {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (E a b : ℝ) :
    Tendsto (fun m => infoValue E s m a b q) atTop (𝓝 0) ∧
    Tendsto (fun m => deriv (infoValue E s m a b) q) atTop (𝓝 0) := by
  constructor
  · have h := ((avgLoss_zero_top hs).sub
      ((Hpart_mean_top hs hq).const_mul (Real.exp (b+a*q)))).const_mul E
    simp only [mul_zero,sub_zero] at h
    apply h.congr
    intro m
    simp [infoValue,totalLoss,paidLoss,hq.ne',avgLoss_closed hs hq m]
  · have h := (((Hpart_mean_top hs hq).const_mul a).sub
      (((Jpart_mean_top hs hq).const_mul (variance s q)).div_const 2)).const_mul
        (-(E*Real.exp b*Real.exp (a*q)))
    simp only [mul_zero,zero_div,sub_zero] at h
    apply h.congr
    intro m
    rw [(infoValue_deriv hs hq E m a b).deriv,waitSlope,avgLoss_closed hs hq m]
    ring

/-- The left-tail part of H is negligible relative to H(0). -/
theorem left_tail_ratio {s q m : ℝ} (hs : 0 < s) (hq : 0 < q) (hm : 0 < m) :
    Phi (dArg s m q) ≤ weight s m/(rootA s q*zArg s m q) := by
  have hr := root_pos hs hq
  have hz : 0 < zArg s m q := by
    unfold zArg
    have := Real.sqrt_pos.mpr hq
    positivity
  have h := mills (mul_pos hr hz)
  have h2 : phi (rootA s q*zArg s m q) = weight s m*phi (zArg s m q) := by
    rw [← reflected_density,← density_cancel hs hq m]
    rfl
  rw [h2] at h
  rw [le_div_iff₀ (mul_pos hr hz),mul_comm]
  exact h.le.trans (mul_le_of_le_one_right (weight_pos s m).le (phi_le_one _))

theorem loss_ratio_top {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun m => avgLoss s m q/avgLoss s m 0) atTop (𝓝 (1/rootA s q)) := by
  have hr := root_pos hs hq
  have h1 : Tendsto (fun m => Phi (dArg s m q)/weight s m) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m => (rootA s q*zArg s m q)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((zArg_top hs hq).const_mul_atTop hr)
    apply squeeze_zero' _ _ h0
    · exact Eventually.of_forall (fun m => (div_pos (Phi_pos _) (weight_pos s m)).le)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
      rw [div_le_iff₀ (weight_pos s m)]
      calc _ ≤ _ := left_tail_ratio hs hq hm
        _ = _ := by rw [div_eq_mul_inv,mul_comm]
  have h2 := h1.add ((Phi_top.comp (zArg_top hs hq)).div_const (rootA s q))
  rw [zero_add] at h2
  apply h2.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
  have hw := weight_pos s m
  have h0 : avgLoss s m 0 = weight s m := by
    rw [avgLoss_zero,max_eq_left hm,weight,neg_div]
  rw [h0,avgLoss_closed hs hq m,Hpart,Jpart]
  simp only [Function.comp_apply]
  field_simp

/-- The certainty-equivalent limit displayed after Proposition 3. -/
theorem certainty_equivalent_limit {s q γ : ℝ} (hs : 0 < s) (hq : 0 < q) (_hγ : 0 < γ) (cost : ℝ) :
    Tendsto (fun m => logGain s m q/γ-cost) atTop
      (𝓝 (Real.log (1+s*q)/(2*γ)-cost)) := by
  have hr := root_pos hs hq
  have h := ((Real.continuousAt_log (one_div_pos.mpr hr).ne').tendsto.comp
    (loss_ratio_top hs hq)).neg
  have he : -Real.log (1/rootA s q) = Real.log (1+s*q)/2 := by
    rw [one_div,Real.log_inv,neg_neg,rootA,Real.log_sqrt (by positivity)]
  rw [he] at h
  have h2 := (h.div_const γ).sub_const cost
  have he2 : Real.log (1+s*q)/2/γ = Real.log (1+s*q)/(2*γ) := by rw [div_div]
  rw [he2] at h2
  apply h2.congr
  intro m
  have h3 := (avgLoss_pos' hs hq.le m).ne'
  have h4 := (avgLoss_pos' hs le_rfl m).ne'
  simp only [Function.comp_apply]
  rw [Real.log_div h3 h4,logGain]
  ring

/-- Theorem 2(i)-(iii). The chosen quantity is the least optimum. It ignores
wealth, ignores the fee once positive, and falls with the cost index a = γRc.
No assumption on the prior is needed. Zero remains optimal as costs rise. -/
theorem static_properties {s m : ℝ} (hs : 0 < s) :
    (∀ E q t a b : ℝ, 0 < E → (infoValue E s m a b q ≤ infoValue E s m a b t ↔
      totalLoss s m a b t ≤ totalLoss s m a b q)) ∧
    (∀ a b d q t : ℝ, 0 < q → 0 < t → chosen s m a b q → chosen s m a d t → q = t) ∧
    (∀ a c b d q t : ℝ, a < c → 0 < q → 0 < t → chosen s m a b q → chosen s m c d t → t < q) ∧
    (∀ a c b d q t : ℝ, a ≤ c → b ≤ d → chosen s m a b q → chosen s m c d t → t ≤ q) := by
  refine ⟨?_,fun a b d q t hq ht h h' => fee_invariance hq ht h h',
    fun a c b d q t hac hq ht h h' => strict_active_demand hs hac hq ht h h',?_⟩
  · intro E q t a b hE
    unfold infoValue
    rw [mul_le_mul_iff_right₀ hE]
    constructor <;> intro h <;> linarith
  · intro a c b d q t hac hbd h h'
    rcases h'.1.eq_or_lt with ht | ht
    · rw [← ht]
      exact h.1
    rcases h.1.eq_or_lt with hq | hq
    · exfalso
      have h1 := entry_strict h' ht
      have h2 := h.2.1 t ht.le
      rw [← hq] at h2
      simp only [totalLoss,if_neg ht.ne',if_true,paidLoss] at h1 h2
      have h3 : Real.exp (b+a*t) ≤ Real.exp (d+c*t) :=
        Real.exp_le_exp.mpr (add_le_add hbd (mul_le_mul_of_nonneg_right hac ht.le))
      have h4 := mul_le_mul_of_nonneg_right h3 (avgLoss_nonneg s m t)
      linarith
    · rcases hac.eq_or_lt with he | hl
      · subst he
        exact (fee_invariance hq ht h h').ge
      · exact (strict_active_demand hs hl hq ht h h').le

/-- Explicit rate in Theorem 2(iv). -/
theorem static_distance_bound {s m a b q : ℝ} (hs : 0 < s) (ha : 0 < a) (hm : 0 < m)
    (hq : 0 < q) (h : chosen s m a b q) :
    0 < (1/(2*a)-1/s)-q ∧
    (1/(2*a)-1/s)-q ≤ (1/a)*(phi (m/(s*Real.sqrt (1/(2*a)-1/s)))/
      (m/(s*Real.sqrt (1/(2*a)-1/s)))) := by
  obtain ⟨h1,h2⟩ := active_distance hs ha hq h
  have hsq := Real.sqrt_pos.mpr hq
  have hr := root_pos hs hq
  have hz : 0 < zArg s m q := by unfold zArg; positivity
  have hw := weight_pos s m
  have hP := half_le_Phi hz.le
  refine ⟨by linarith,?_⟩
  rw [h2]
  have hQ : 0 < 1/(2*a)-1/s := hq.trans h1
  have hsQ := Real.sqrt_pos.mpr hQ
  have hle : m/(s*Real.sqrt (1/(2*a)-1/s)) ≤ zArg s m q := by
    unfold zArg
    rw [div_div]
    apply div_le_div_of_nonneg_left hm.le (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1.le) hs.le
  have hx : 0 < m/(s*Real.sqrt (1/(2*a)-1/s)) := by positivity
  generalize m/(s*Real.sqrt (1/(2*a)-1/s)) = x at hle hx
  have h3 : Phi (dArg s m q)/(2*a*Hpart s m q) ≤ (1/a)*(phi (zArg s m q)/zArg s m q) := by
    have hm1 := mills (mul_pos hr hz)
    have hm2 : phi (rootA s q*zArg s m q) = weight s m*phi (zArg s m q) := by
      rw [← reflected_density,← density_cancel hs hq m]
      rfl
    have hm3 : Phi (dArg s m q) ≤ weight s m*phi (zArg s m q)/(rootA s q*zArg s m q) := by
      rw [le_div_iff₀ (mul_pos hr hz),mul_comm,← hm2]
      exact hm1.le
    have hj : weight s m/(2*rootA s q) ≤ Hpart s m q := by
      have : weight s m/(2*rootA s q) ≤ Jpart s m q := by
        unfold Jpart
        rw [div_le_div_iff₀ (by positivity) hr]
        have := mul_le_mul_of_nonneg_left hP (mul_pos hw hr).le
        linarith
      exact this.trans (le_add_of_nonneg_left (Phi_pos _).le)
    have hp := phi_pos (zArg s m q)
    calc _ ≤ (weight s m*phi (zArg s m q)/(rootA s q*zArg s m q))/
          (2*a*(weight s m/(2*rootA s q))) := by
          apply div_le_div₀ (by positivity) hm3 (by positivity)
          exact mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by field_simp
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hphi : phi (zArg s m q) ≤ phi x := by
    rw [phi_formula,phi_formula]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ hx.le hle 2
    linarith
  exact div_le_div₀ (phi_pos x).le hphi hx hle

/-- Theorem 2(iv). For any selection of active optima, the quantity tends to the
common information limit as the prior mean rises. -/
theorem static_high_prior {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s)
    {b q : ℝ → ℝ} (h : ∀ᶠ m in atTop, 0 < q m ∧ chosen s m a (b m) (q m)) :
    Tendsto q atTop (𝓝 (1/(2*a)-1/s)) ∧
    Tendsto (fun m => m*((1/(2*a)-1/s)-q m)) atTop (𝓝 0) := by
  have hQ : 0 < 1/(2*a)-1/s := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) hsa
  have hsQ := Real.sqrt_pos.mpr hQ
  let k := s*Real.sqrt (1/(2*a)-1/s)
  have hk : 0 < k := mul_pos hs hsQ
  have hx : Tendsto (fun m : ℝ => m/k) atTop atTop := tendsto_id.atTop_div_const hk
  have hphi : Tendsto phi atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(x^2)/2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const
          (by norm_num : (0:ℝ) < 2))).congr (fun x => by simp [neg_div])
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ((Real.sqrt (2*Real.pi))⁻¹)
    rw [mul_zero] at h2
    exact h2.congr (fun x => (phi_formula x).symm)
  have hp : Tendsto (fun m => phi (m/k)) atTop (𝓝 0) := hphi.comp hx
  have hsecond : Tendsto (fun m => m*((1/(2*a)-1/s)-q m)) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => (1/a*k)*phi (m/k)) atTop (𝓝 0) := by
      simpa using hp.const_mul (1/a*k)
    apply squeeze_zero' _ _ hu
    · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with m hm h0
      exact mul_nonneg h0.le (static_distance_bound hs ha h0 hm.1 hm.2).1.le
    · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with m hm h0
      calc _ ≤ m*((1/a)*(phi (m/k)/(m/k))) :=
            mul_le_mul_of_nonneg_left (static_distance_bound hs ha h0 hm.1 hm.2).2 h0.le
        _ = _ := by field_simp
  refine ⟨?_,hsecond⟩
  have hd : Tendsto (fun m => (1/(2*a)-1/s)-q m) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hsecond
    · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with m hm h0
      exact (static_distance_bound hs ha h0 hm.1 hm.2).1.le
    · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with m hm h0
      exact le_mul_of_one_le_left
        (static_distance_bound hs ha (by linarith) hm.1 hm.2).1.le h0
  have := hd.const_sub (1/(2*a)-1/s)
  simpa using this

end IA
