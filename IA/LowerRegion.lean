import IA.Recursion

/-! Proposition 4(iii), lower part. A fourth-moment martingale replaces the
maximal inequality and Ito's formula in the written proof. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

theorem std_mgf : mgf (fun x => x) stdLaw = fun t : ℝ => Real.exp (t^2/2) := by
  unfold stdLaw
  rw [mgf_fun_id_gaussianReal]
  funext t
  simp

theorem std_pow_integrable (n : ℕ) : Integrable (fun z : ℝ => z^n) stdLaw := by
  have h : MemLp (id : ℝ → ℝ) (n:NNReal) stdLaw := memLp_id_gaussianReal _
  have h2 := h.integrable_norm_pow'
  refine h2.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  simp

theorem std_moment (n : ℕ) :
    ∫ z : ℝ, z^n ∂stdLaw = iteratedDeriv n (fun t : ℝ => Real.exp (t^2/2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := stdLaw)
    (by unfold stdLaw; rw [integrableExpSet_fun_id_gaussianReal]; simp) n
  rw [std_mgf] at h
  rw [h]
  rfl

theorem poly_exp_deriv {p : ℝ → ℝ} {d x : ℝ} (hp : HasDerivAt p d x) :
    HasDerivAt (fun t => p t*Real.exp (t^2/2)) ((d+p x*x)*Real.exp (x^2/2)) x := by
  have h : HasDerivAt (fun t : ℝ => t^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1
    simp
  convert hp.mul h.exp using 1
  ring

theorem exp_d1 : deriv (fun t : ℝ => Real.exp (t^2/2)) = fun t => t*Real.exp (t^2/2) := by
  funext x
  have h := (poly_exp_deriv (hasDerivAt_const x (1:ℝ))).deriv
  simpa using h

theorem exp_d2 : deriv (fun t : ℝ => t*Real.exp (t^2/2)) =
    fun t => (1+t^2)*Real.exp (t^2/2) := by
  funext x
  have h := (poly_exp_deriv (hasDerivAt_id x)).deriv
  simp only [id_eq] at h
  rw [h]
  ring

theorem exp_d3 : deriv (fun t : ℝ => (1+t^2)*Real.exp (t^2/2)) =
    fun t => (3*t+t^3)*Real.exp (t^2/2) := by
  funext x
  have h0 : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1
    simp
  rw [(poly_exp_deriv h0).deriv]
  ring

theorem exp_d4 : deriv (fun t : ℝ => (3*t+t^3)*Real.exp (t^2/2)) =
    fun t => (3+6*t^2+t^4)*Real.exp (t^2/2) := by
  funext x
  have h0 : HasDerivAt (fun t : ℝ => 3*t+t^3) (3+3*x^2) x := by
    convert ((hasDerivAt_id x).const_mul 3).add ((hasDerivAt_id x).pow 3) using 1
    simp
  rw [(poly_exp_deriv h0).deriv]
  ring

theorem std_moment_one : ∫ z : ℝ, z ∂stdLaw = 0 := by
  have h := std_moment 1
  simp only [pow_one] at h
  rw [h,iteratedDeriv_one,exp_d1]
  simp

theorem std_moment_two : ∫ z : ℝ, z^2 ∂stdLaw = 1 := by
  rw [std_moment,iteratedDeriv_succ',iteratedDeriv_one,exp_d1,exp_d2]
  simp

theorem std_moment_three : ∫ z : ℝ, z^3 ∂stdLaw = 0 := by
  rw [std_moment,iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_one,exp_d1,exp_d2,exp_d3]
  simp

theorem std_moment_four : ∫ z : ℝ, z^4 ∂stdLaw = 3 := by
  rw [std_moment,iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_one,
    exp_d1,exp_d2,exp_d3,exp_d4]
  simp

/-- Gaussian average of a polynomial of degree four. -/
theorem quartic_average (A B C y σ : ℝ) :
    Integrable (fun z : ℝ => A+B*(y+σ*z)^2+C*(y+σ*z)^4) stdLaw ∧
    ∫ z : ℝ, A+B*(y+σ*z)^2+C*(y+σ*z)^4 ∂stdLaw =
      A+B*(y^2+σ^2)+C*(y^4+6*y^2*σ^2+3*σ^4) := by
  have h1 : Integrable (fun z : ℝ => z) stdLaw := by simpa using std_pow_integrable 1
  have h2 := std_pow_integrable 2
  have h3 := std_pow_integrable 3
  have h4 := std_pow_integrable 4
  let c0 := A+B*y^2+C*y^4
  let c1 := 2*B*y*σ+4*C*y^3*σ
  let c2 := B*σ^2+6*C*y^2*σ^2
  let c3 := 4*C*y*σ^3
  let c4 := C*σ^4
  have he : (fun z : ℝ => A+B*(y+σ*z)^2+C*(y+σ*z)^4) =
      fun z => (((c0+c1*z)+c2*z^2)+c3*z^3)+c4*z^4 := by
    funext z
    simp only [c0,c1,c2,c3,c4]
    ring
  have i1 : Integrable (fun z : ℝ => c0+c1*z) stdLaw := (integrable_const _).add (h1.const_mul c1)
  have i2 : Integrable (fun z : ℝ => (c0+c1*z)+c2*z^2) stdLaw := i1.add (h2.const_mul c2)
  have i3 : Integrable (fun z : ℝ => ((c0+c1*z)+c2*z^2)+c3*z^3) stdLaw := i2.add (h3.const_mul c3)
  have i4 : Integrable (fun z : ℝ => (((c0+c1*z)+c2*z^2)+c3*z^3)+c4*z^4) stdLaw :=
    i3.add (h4.const_mul c4)
  refine ⟨by rw [he]; exact i4,?_⟩
  rw [he,integral_add i3 (h4.const_mul c4),integral_add i2 (h3.const_mul c3),
    integral_add i1 (h2.const_mul c2),integral_add (integrable_const _) (h1.const_mul c1),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    std_moment_one,std_moment_two,std_moment_three,std_moment_four]
  simp only [integral_const,probReal_univ,one_smul,c0,c1,c2,c3,c4]
  ring

theorem exposure_sq {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) :
    (exposure s δ)^2 = s-variance s δ := by
  unfold exposure
  rw [max_eq_left hδ,Real.sq_sqrt]
  rw [variance_split hs hδ]
  positivity

theorem variance_le {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) : variance s q ≤ s := by
  unfold variance
  exact div_le_self hs.le (by have := mul_nonneg hs.le hq; linarith)

theorem variance_anti {s p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (h : p ≤ q) :
    variance s q ≤ variance s p := by
  unfold variance
  apply div_le_div_of_nonneg_left hs.le
  · have := mul_nonneg hs.le hp; linarith
  · have := mul_le_mul_of_nonneg_left h hs.le; linarith

/-- The clock of the posterior mean runs at most at speed s². -/
theorem clock_bound {s p t : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    variance s p - variance s (p+t) ≤ s^2*t := by
  rw [increment_clock hs hp ht]
  have h1 := variance_le hs hp
  have h2 := variance_le hs (add_nonneg hp ht)
  have h3 := (variance_pos hs hp).le
  have := mul_le_mul h1 h2 (variance_pos hs (add_nonneg hp ht)).le hs.le
  calc _ ≤ s*s*t := mul_le_mul_of_nonneg_right this ht
    _ = _ := by ring

/-- (y-d)₊ is at most y²/(4d). -/
theorem positive_part_quadratic {d y : ℝ} (hd : 0 < d) : max (y-d) 0 ≤ y^2/(4*d) := by
  apply max_le _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y-2*d)]

/-- A squared scale as a variance. -/
def sqv (σ : ℝ) : NNReal := ⟨σ^2, sq_nonneg σ⟩

/-- Rescaling the standard normal law. -/
theorem scale_law (σ : ℝ) :
    Measure.map (fun z => σ*z) stdLaw = gaussianReal 0 (sqv σ) := by
  unfold stdLaw
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  rfl

/-- Two independent Gaussian moves compose to one. -/
theorem gaussian_compose {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    {p q r : ℝ} (h : r^2 = p^2+q^2) (m : ℝ) :
    ∫ z, ∫ w, f (m+p*z+q*w) ∂stdLaw ∂stdLaw = ∫ z, f (m+r*z) ∂stdLaw := by
  have hone (σ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ z, g (σ*z) ∂stdLaw = ∫ x, g x ∂gaussianReal 0 (sqv σ) := by
    rw [← scale_law σ,integral_map (by fun_prop) hg.aestronglyMeasurable]
  have h1 : ∫ z, f (m+r*z) ∂stdLaw =
      ∫ x, f (m+x) ∂gaussianReal 0 (sqv r) :=
    hone r (fun x => f (m+x)) (by fun_prop)
  have hv : sqv r = (sqv p)+(sqv q) :=
    NNReal.eq h
  have hc : gaussianReal 0 (sqv r) =
      (gaussianReal 0 (sqv p)).conv (gaussianReal 0 (sqv q)) := by
    rw [gaussianReal_conv_gaussianReal,hv,add_zero]
  rw [h1,hc,integral_conv]
  · have h2 (x : ℝ) : ∫ y, f (m+(x+y)) ∂gaussianReal 0 (sqv q) =
        ∫ w, f (m+x+q*w) ∂stdLaw := by
      rw [← hone q (fun y => f (m+(x+y))) (by fun_prop)]
      simp only [add_assoc]
    simp_rw [h2]
    apply hone p (fun x => ∫ w, f (m+x+q*w) ∂stdLaw)
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · exact fun x => (hf.comp (by fun_prop)).aestronglyMeasurable
    · exact fun x => Eventually.of_forall fun w => hb _
    · exact integrable_const _
    · exact Eventually.of_forall fun w => hf.comp (by fun_prop)
  · apply (integrable_const (1:ℝ)).mono'
    · exact (hf.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => hb _

/-- Markov property of the wait: waiting p and then q is waiting p+q. -/
theorem ell_compose {s p q : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q) (m : ℝ) :
    ∫ z, avgLoss (variance s p) (m+exposure s p*z) q ∂stdLaw = avgLoss s m (p+q) := by
  have hv := variance_pos hs hp
  have hvv : 0 < variance s (p+q) := variance_pos hs (add_nonneg hp hq)
  have hr : (exposure s (p+q))^2 = (exposure s p)^2+(exposure (variance s p) q)^2 := by
    rw [exposure_sq hs (add_nonneg hp hq),exposure_sq hs hp,exposure_sq hv hq,update hs hp hq]
    ring
  have h := gaussian_compose (ell_class.cont_mean hvv)
    (fun x => by rw [abs_of_pos (ell_pos _ _)]; exact ell_le_one hvv x) hr m
  have he (t x z : ℝ) (ht : 0 ≤ t) (r : ℝ) :
      kernelLoss r x t z = ell (variance r t) (x+exposure r t*z) := by
    unfold kernelLoss ell
    rw [max_eq_left ht]
  unfold avgLoss
  simp_rw [he q _ _ hq,he (p+q) _ _ (add_nonneg hp hq),update hs hp hq]
  exact h

/-- Below R - D the loss from any grid rule is at least the loss from stopping.
The bound on d is implied by d ≥ D(q) in the paper. T is the information limit. -/
theorem grid_stop_low {s a T d δ : ℝ} (hs : 0 < s) (ha : 0 < a) (hT : 0 < T)
    (hδ : 0 < δ) (hlimit : variance s T ≤ 2*a) (hd : 0 < d)
    (far : s^4*T ≤ 2*a*variance s T*d^2) (n : ℕ) :
    1 ≤ gridLoss a δ n s (-d) := by
  let S := variance s T
  have hS : 0 < S := variance_pos hs hT.le
  let V := fun t : ℝ => s-variance s t
  let C := 1/(32*d^2*S)
  have hC : 0 < C := by positivity
  let B := 6*C*(s-S)
  have hVT : s-S ≤ s^2*T := by
    have := clock_bound hs le_rfl hT.le
    simpa [variance,S] using this
  have hVT0 : 0 ≤ s-S := sub_nonneg.mpr (variance_le hs hT.le)
  have hB0 : 0 ≤ B := by positivity
  have hB : B*s^2 ≤ a := by
    have h1 : B*s^2 ≤ 6*C*(s^2*T)*s^2 := by
      have := mul_le_mul_of_nonneg_left hVT (show 0 ≤ 6*C*s^2 by positivity)
      calc _ = 6*C*s^2*(s-S) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h2 : 6*C*(s^2*T)*s^2 = 6*(s^4*T)/(32*d^2*S) := by
      simp only [C]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 0 < a*S*d^2 := by positivity
    linarith
  let Z := fun (t m : ℝ) =>
    (1+a*t-3*C*(V t)^2)+(6*C*V t-B)*(m+d)^2+(-C)*(m+d)^4
  have hZint (t m σ : ℝ) : Integrable (fun z => Z t (m+σ*z)) stdLaw ∧
      ∫ z, Z t (m+σ*z) ∂stdLaw = (1+a*t-3*C*(V t)^2)+(6*C*V t-B)*((m+d)^2+σ^2)+
        (-C)*((m+d)^4+6*(m+d)^2*σ^2+3*σ^4) := by
    have hq := quartic_average (1+a*t-3*C*(V t)^2) (6*C*V t-B) (-C) (m+d) σ
    have he : (fun z => Z t (m+σ*z)) = fun z => (1+a*t-3*C*(V t)^2)+
        (6*C*V t-B)*((m+d)+σ*z)^2+(-C)*((m+d)+σ*z)^4 := by
      funext z
      simp only [Z]
      ring
    rw [he]
    exact hq
  have hstep (t r m : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
      Z t m ≤ ∫ z, Z (t+r) (m+exposure (variance s t) r*z) ∂stdLaw := by
    rw [(hZint _ _ _).2]
    have hsq := exposure_sq (variance_pos hs ht) hr
    rw [update hs ht hr] at hsq
    have hV : V (t+r) = V t+(exposure (variance s t) r)^2 := by
      simp only [V]
      rw [hsq]
      ring
    have hclock : (exposure (variance s t) r)^2 ≤ s^2*r := by
      rw [hsq]
      exact clock_bound hs ht hr
    have hgain : B*(exposure (variance s t) r)^2 ≤ a*r := by
      calc _ ≤ B*(s^2*r) := mul_le_mul_of_nonneg_left hclock hB0
        _ = (B*s^2)*r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB hr
    rw [hV]
    simp only [Z]
    generalize exposure (variance s t) r = σ at *
    have he : (1+a*(t+r)-3*C*(V t+σ^2)^2)+(6*C*(V t+σ^2)-B)*((m+d)^2+σ^2)+
        (-C)*((m+d)^4+6*(m+d)^2*σ^2+3*σ^4) =
        ((1+a*t-3*C*(V t)^2)+(6*C*V t-B)*(m+d)^2+(-C)*(m+d)^4)+(a*r-B*σ^2) := by ring
    rw [he]
    linarith
  have hstopZ (t m : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
      Z t m ≤ Real.exp (a*t)*ell (variance s t) m := by
    have hv := variance_pos hs ht
    have hSv : S ≤ variance s t := variance_anti hs ht htT
    have hVk : V t ≤ s-S := by simp only [V]; linarith
    have h1 : (max m 0)^2/(2*variance s t) ≤ C*(m+d)^4 := by
      have hp := positive_part_quadratic (y := m+d) hd
      rw [show m+d-d = m by ring] at hp
      have hp2 := pow_le_pow_left₀ (le_max_right m 0) hp 2
      calc (max m 0)^2/(2*variance s t) ≤ ((m+d)^2/(4*d))^2/(2*S) := by
            apply div_le_div₀ (by positivity) hp2 (by positivity)
            linarith
        _ = _ := by simp only [C]; field_simp; ring
    have h2 := Real.add_one_le_exp (a*t+-((max m 0)^2/(2*variance s t)))
    rw [Real.exp_add] at h2
    refine le_trans ?_ h2
    have h3 : 0 ≤ 3*C*(V t)^2 := by positivity
    have h4 : (6*C*V t-B)*(m+d)^2 ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left hVk (show 0 ≤ 6*C by positivity)
      simp only [B]
      linarith
    simp only [Z]
    linarith
  have hafter (t r m : ℝ) (ht : T ≤ t) (hr : 0 ≤ r) :
      Real.exp (a*t)*ell (variance s t) m ≤
      Real.exp (a*(t+r))*avgLoss (variance s t) m r := by
    have ht0 := hT.le.trans ht
    have h1 := one_step_after_cut (variance_pos hs ht0)
      ((variance_anti hs hT.le ht).trans hlimit) hr m
    rw [mul_add,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a*t)).le
  have hker (v x r : ℝ) (hr : 0 ≤ r) :
      ∫ z, ell (variance v r) (x+exposure v r*z) ∂stdLaw = avgLoss v x r := by
    simp only [avgLoss,kernelLoss,ell,max_eq_left hr]
  let U := fun (k : ℕ) (m : ℝ) =>
    if (k:ℝ)*δ ≤ T then Z (k*δ) m else Real.exp (a*(k*δ))*ell (variance s (k*δ)) m
  have hcast (k : ℕ) : ((k+1:ℕ):ℝ)*δ = k*δ+δ := by push_cast; ring
  have h := gridLoss_lower (a := a) hs hδ.le U ?_ ?_ ?_ n 0 (-d)
  · have h0 : U 0 (-d) = 1 := by simp [U,Z,V,variance,hT.le]
    rw [h0] at h
    simpa [variance] using h
  · intro k m
    by_cases h : (k:ℝ)*δ ≤ T
    · simp only [U,if_pos h]
      exact hstopZ _ m (by positivity) h
    · simp only [U,if_neg h]
      exact le_rfl
  · intro k m
    have ht0 : 0 ≤ (k:ℝ)*δ := by positivity
    by_cases h : ((k+1:ℕ):ℝ)*δ ≤ T
    · have hk : (k:ℝ)*δ ≤ T := by rw [hcast] at h; linarith
      simp only [U,if_pos h,if_pos hk]
      rw [hcast]
      exact hstep _ _ m ht0 hδ.le
    · simp only [U,if_neg h]
      rw [integral_const_mul,hcast,← update hs ht0 hδ.le,hker _ _ _ hδ.le]
      by_cases hk : (k:ℝ)*δ ≤ T
      · rw [if_pos hk]
        rw [hcast,not_le] at h
        have hr : 0 ≤ T-k*δ := by linarith
        have hr' : 0 ≤ k*δ+δ-T := by linarith
        have hvk := variance_pos hs ht0
        have e1 : variance (variance s (k*δ)) (T-k*δ) = S := by
          rw [update hs ht0 hr]
          congr 1
          ring
        have hc := ell_compose hvk hr hr' m
        rw [e1] at hc
        have e2 : T-k*δ+(k*δ+δ-T) = δ := by ring
        rw [e2] at hc
        rw [← hc,← integral_const_mul]
        have h1 := hstep _ _ m ht0 hr
        have e3 : k*δ+(T-k*δ) = T := by ring
        rw [e3] at h1
        refine h1.trans ?_
        apply integral_mono (hZint _ _ _).1
        · apply Integrable.const_mul
          apply (integrable_const (μ := stdLaw) (1:ℝ)).mono'
          · have hq : Continuous (fun x => avgLoss S x (k*δ+δ-T)) := by
              have hSr := variance_pos hS hr'
              have he : (fun x => avgLoss S x (k*δ+δ-T)) = fun x =>
                  ∫ z, ell (variance S (k*δ+δ-T)) (x+exposure S (k*δ+δ-T)*z) ∂stdLaw :=
                funext (fun x => (hker _ _ _ hr').symm)
              rw [he]
              apply continuous_of_dominated (bound := fun _ => (1:ℝ))
              · exact fun x => (ell_class.integrable hSr x _).aestronglyMeasurable
              · refine fun x => Eventually.of_forall fun w => ?_
                rw [Real.norm_eq_abs,abs_of_pos (ell_pos _ _)]
                exact ell_le_one hSr _
              · exact integrable_const _
              · exact Eventually.of_forall fun w =>
                  (ell_class.cont_mean hSr).comp (by fun_prop)
            exact (hq.comp (by fun_prop)).aestronglyMeasurable
          · refine Eventually.of_forall fun z => ?_
            rw [Real.norm_eq_abs,abs_of_nonneg (avgLoss_nonneg _ _ _)]
            have := (avgLoss_strictAnti hS (m+exposure (variance s (k*δ)) (T-k*δ)*z)).antitoneOn
              (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr') hr'
            exact this.trans (by rw [ell_avgLoss]; exact ell_le_one hS _)
        · intro z
          have h2 := hstopZ T (m+exposure (variance s (k*δ)) (T-k*δ)*z) hT.le le_rfl
          have h3 := hafter T (k*δ+δ-T) (m+exposure (variance s (k*δ)) (T-k*δ)*z) le_rfl hr'
          have e4 : T+(k*δ+δ-T) = k*δ+δ := by ring
          rw [e4] at h3
          exact h2.trans h3
      · rw [if_neg hk]
        exact hafter _ _ m (le_of_lt (not_le.mp hk)) hδ.le
  · intro k m
    by_cases h : ((k+1:ℕ):ℝ)*δ ≤ T
    · simp only [U,if_pos h]
      exact (hZint _ _ _).1
    · simp only [U,if_neg h]
      exact (ell_class.integrable (variance_pos hs (by positivity)) _ _).const_mul _

/-- The explicit lower stopping region of Proposition 4. -/
theorem stop_low {s a T d : ℝ} (hs : 0 < s) (ha : 0 < a) (hT : 0 < T)
    (hlimit : variance s T ≤ 2*a) (hd : 0 < d)
    (far : s^4*T ≤ 2*a*variance s T*d^2) :
    minLoss a s (-d) = ell s (-d) := by
  apply le_antisymm (minLoss_le_ell hs a _)
  rw [ell_low (by linarith)]
  exact le_minLoss (fun δ hδ n => grid_stop_low hs ha hT hδ hlimit hd far n)

end IA
