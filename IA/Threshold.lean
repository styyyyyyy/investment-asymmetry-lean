import IA.LowerRegion

/-! Proposition 4(i) at x = R. The rule stops near a lower level or far above R,
or at a small time cap. The supersolution is an exponential of a shifted square,
so no exit-time expansion is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

theorem sq_mul_phi_le (z : ℝ) : z^2*phi z ≤ 1 := by
  rw [phi_formula]
  have h1 : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num]
    rw [Real.le_sqrt' (by norm_num)]
    linarith [Real.two_le_pi]
  have h2 : z^2*Real.exp (-(z^2)/2) ≤ 2 := by
    have h3 := Real.add_one_le_exp (z^2/2)
    have h4 : Real.exp (-(z^2)/2) = (Real.exp (z^2/2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h5 : 0 ≤ z^2*Real.exp (-(z^2)/2) := by positivity
  have h6 : 0 ≤ (Real.sqrt (2*Real.pi))⁻¹ := by positivity
  calc _ = (Real.sqrt (2*Real.pi))⁻¹*(z^2*Real.exp (-(z^2)/2)) := by ring
    _ ≤ 1/2*2 := mul_le_mul h1 h2 h5 (by norm_num)
    _ = 1 := by norm_num

/-- One Gaussian step applied to a flatter loss, with an explicit error. -/
theorem flat_step {r t u : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    avgLoss r u t ≤ weight r u*((1+(zArg r u t)⁻¹^3)/rootA r t) := by
  have hz : 0 < zArg r u t := by
    unfold zArg
    have := Real.sqrt_pos.mpr ht
    positivity
  have hq := root_pos hr ht
  have hw := weight_pos r u
  rw [avgLoss_closed hr ht u,Hpart]
  have hm1 := mills (mul_pos hq hz)
  have hm2 : phi (rootA r t*zArg r u t) = weight r u*phi (zArg r u t) := by
    rw [← reflected_density,← density_cancel hr ht u]
    rfl
  rw [hm2] at hm1
  have h1 : phi (zArg r u t) ≤ (zArg r u t)⁻¹^2 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact sq_mul_phi_le _
  have h2 : Phi (dArg r u t) ≤ weight r u*((zArg r u t)⁻¹^3/rootA r t) := by
    have h3 : Phi (dArg r u t) ≤ weight r u*phi (zArg r u t)/(rootA r t*zArg r u t) := by
      rw [le_div_iff₀ (mul_pos hq hz),mul_comm]
      exact hm1.le
    refine h3.trans ?_
    calc _ ≤ weight r u*(zArg r u t)⁻¹^2/(rootA r t*zArg r u t) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 hw.le
      _ = _ := by field_simp
  have h4 : Jpart r u t ≤ weight r u*(1/rootA r t) := by
    unfold Jpart
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hw.le (Phi_lt_one _).le) hq.le
  calc _ ≤ weight r u*((zArg r u t)⁻¹^3/rootA r t)+weight r u*(1/rootA r t) := add_le_add h2 h4
    _ = _ := by ring

/-- For small steps the discount cannot offset the convexity gain. -/
theorem small_step {S α ρ C : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hS : 0 < S)
    (h : 2*α < ρ*S) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Real.exp (α*δ)*(1+C*(Real.sqrt δ)^3) ≤ Real.sqrt (1+ρ*S*δ) := by
  have hc : Tendsto (fun δ : ℝ => 2*α*(ρ*S)*δ+2*C*Real.sqrt δ+C^2*δ^2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun δ : ℝ => 2*α*(ρ*S)*δ+2*C*Real.sqrt δ+C^2*δ^2) := by fun_prop
    simpa using (this.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h1 := hc.eventually (Iio_mem_nhds (show 0 < ρ*S-2*α by linarith))
  have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1/(2*α) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [h1,h2,self_mem_nhdsWithin] with δ h1 h2 h3
  have hδ : 0 < δ := h3
  have h1' : 2*α*(ρ*S)*δ+2*C*Real.sqrt δ+C^2*δ^2 < ρ*S-2*α := h1
  have h4 : 0 < 1-2*α*δ := by
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have hr := Real.sqrt_nonneg δ
  have hr2 := Real.sq_sqrt hδ.le
  apply Real.le_sqrt_of_sq_le
  have h5 : (Real.exp (α*δ))^2 ≤ 1/(1-2*α*δ) := by
    rw [← Real.exp_nat_mul,le_div_iff₀ h4]
    have h6 := Real.add_one_le_exp (-(2*α*δ))
    have h7 : Real.exp ((2:ℕ)*(α*δ))*Real.exp (-(2*α*δ)) = 1 := by
      rw [← Real.exp_add,Real.exp_eq_one_iff]
      push_cast
      ring
    have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos ((2:ℕ)*(α*δ))).le
    rw [h7] at h8
    linarith
  have h9 : (Real.sqrt δ)^3 = δ*Real.sqrt δ := by
    calc _ = (Real.sqrt δ)^2*Real.sqrt δ := by ring
      _ = _ := by rw [hr2]
  rw [mul_pow,h9]
  have h10 : (1+C*(δ*Real.sqrt δ))^2 ≤ (1+ρ*S*δ)*(1-2*α*δ) := by
    have e : (1+C*(δ*Real.sqrt δ))^2 = 1+δ*(2*C*Real.sqrt δ+C^2*(δ*(Real.sqrt δ)^2)) := by ring
    have e2 : (1+ρ*S*δ)*(1-2*α*δ) = 1+δ*(ρ*S-2*α-2*α*(ρ*S)*δ) := by ring
    rw [e,e2,hr2]
    have : δ*(2*C*Real.sqrt δ+C^2*(δ*δ)) ≤ δ*(ρ*S-2*α-2*α*(ρ*S)*δ) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      have : C^2*(δ*δ) = C^2*δ^2 := by ring
      linarith
    linarith
  calc _ ≤ 1/(1-2*α*δ)*((1+ρ*S*δ)*(1-2*α*δ)) :=
        mul_le_mul h5 h10 (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Proposition 4(i) at the investment threshold. -/
theorem continue_at_threshold {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s) :
    minLoss a s 0 < ell s 0 := by
  -- constants
  let ρ := (1+2*a/s)/2
  have hx : 2*a/s < 1 := (div_lt_one hs).mpr hsa
  have hx0 : 0 < 2*a/s := by positivity
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρs : 2*a < ρ*s := by
    have : ρ*s = (s+2*a)/2 := by simp only [ρ]; field_simp
    linarith
  let α := (2*a+ρ*s)/4
  have hα : a < α := by simp only [α]; linarith
  have hα0 : 0 < α := ha.trans hα
  have hαρ : 2*α < ρ*s := by simp only [α]; linarith
  let M := 2/(1-ρ)
  have hM : 0 < M := div_pos two_pos (by linarith)
  have hMρ : ρ*(M+1)^2 ≤ M^2 := by
    have he : 0 < 1-ρ := by linarith
    have hMe : M*(1-ρ) = 2 := by simp only [M]; field_simp
    have h1 : (M+1)^2 = M^2*(1+(1-ρ)/2)^2 := by
      have : M+1 = M*(1+(1-ρ)/2) := by linarith
      rw [this]; ring
    rw [h1]
    have h2 : ρ*(1+(1-ρ)/2)^2 ≤ 1 := by nlinarith [sq_nonneg (1-ρ),mul_pos hρ0 he]
    calc _ = M^2*(ρ*(1+(1-ρ)/2)^2) := by ring
      _ ≤ M^2*1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := mul_one _
  -- the time cap
  have hvc : ContinuousAt (variance s) 0 := by unfold variance; fun_prop (disch := simp)
  have hv0 : variance s 0 = s := by simp [variance]
  have hcap : ∀ᶠ η in 𝓝[>] (0:ℝ), s/2 < variance s η ∧ 2*α < ρ*variance s η := by
    have h1 : Tendsto (variance s) (𝓝[>] 0) (𝓝 s) := by
      rw [← hv0] 
      simpa [hv0] using hvc.continuousWithinAt.tendsto (s := Ioi 0)
    have h2 := h1.eventually (Ioi_mem_nhds (show s/2 < s by linarith))
    have h3 := (h1.const_mul ρ).eventually (Ioi_mem_nhds hαρ)
    filter_upwards [h2,h3] with η h4 h5
    exact ⟨h4,h5⟩
  obtain ⟨η,⟨hη1,hη2⟩,hη⟩ := (hcap.and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη
  let S := variance s η
  have hS : 0 < S := variance_pos hs hη0.le
  -- the lower level
  let b := Real.sqrt ((α-a)*η*(2*S)/(ρ*(M+1)^2))
  have hbpos : 0 < (α-a)*η*(2*S)/(ρ*(M+1)^2) := by
    have : 0 < α-a := by linarith
    positivity
  have hb : 0 < b := Real.sqrt_pos.mpr hbpos
  have hb2 : ρ*((M+1)*b)^2/(2*S) = (α-a)*η := by
    rw [mul_pow,Real.sq_sqrt hbpos.le]
    field_simp
  let c := b/2
  have hc : 0 < c := by positivity
  -- the grid
  have hsmall := small_step (S := S) (C := (s/c)^3) hα0 hρ0 hS hη2
  obtain ⟨n,hn,hn0⟩ : ∃ n : ℕ, Real.exp (α*(η/n))*(1+(s/c)^3*(Real.sqrt (η/n))^3) ≤
      Real.sqrt (1+ρ*S*(η/n)) ∧ 0 < n := by
    have ht : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_const_div_atTop_nhds_zero_nat η,?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0:ℝ) < n := by exact_mod_cast hn
      exact div_pos hη0 this
    exact ((ht.eventually hsmall).and (eventually_gt_atTop 0)).exists
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  let δ := η/n
  have hδ : 0 < δ := div_pos hη0 hnR
  have hnδ : n*δ = η := by simp only [δ]; field_simp
  have htime (k : ℕ) (hk : k ≤ n) : (k:ℝ)*δ ≤ η := by
    rw [← hnδ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ.le
  have hSv (k : ℕ) (hk : k ≤ n) : S ≤ variance s (k*δ) :=
    variance_anti hs (by positivity) (htime k hk)
  let K := Real.exp (ρ*c^2/(2*S))
  have hK : 0 < K := Real.exp_pos _
  let U := fun (k : ℕ) (m : ℝ) =>
    K*Real.exp (α*(k*δ))*ell (variance s (k*δ)/ρ) (m+b)
  have hellρ (k : ℕ) (m : ℝ) : ell (variance s (k*δ)/ρ) (m+b) =
      Real.exp (-(ρ*(max (m+b) 0)^2/(2*variance s (k*δ)))) := by
    unfold ell
    congr 2
    field_simp
  have hdisc (k : ℕ) : Real.exp (a*(k*δ)) ≤ Real.exp (α*(k*δ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα.le (by positivity))
  have hlow (k : ℕ) (hk : k ≤ n) (m : ℝ) (hm : m+b ≤ c) :
      Real.exp (a*(k*δ))*ell (variance s (k*δ)) m ≤ U k m := by
    have hv := hS.trans_le (hSv k hk)
    have h1 : 1 ≤ K*ell (variance s (k*δ)/ρ) (m+b) := by
      rw [hellρ,← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have h2 : (max (m+b) 0)^2 ≤ c^2 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le hm hc.le) 2
      have h3 : ρ*(max (m+b) 0)^2/(2*variance s (k*δ)) ≤ ρ*c^2/(2*S) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 hρ0.le) (by positivity)
        linarith [hSv k hk]
      linarith
    calc _ ≤ Real.exp (a*(k*δ))*1 :=
          mul_le_mul_of_nonneg_left (ell_le_one hv m) (Real.exp_pos _).le
      _ ≤ Real.exp (α*(k*δ))*(K*ell (variance s (k*δ)/ρ) (m+b)) :=
          mul_le_mul (hdisc k) h1 zero_le_one (Real.exp_pos _).le
      _ = _ := by simp only [U]; ring
  have hhigh (k : ℕ) (hk : k ≤ n) (m : ℝ) (hm : M*b ≤ m) :
      Real.exp (a*(k*δ))*ell (variance s (k*δ)) m ≤ U k m := by
    have hv := hS.trans_le (hSv k hk)
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
    have hKone : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
    have h1 : ell (variance s (k*δ)) m ≤ ell (variance s (k*δ)/ρ) (m+b) := by
      rw [hellρ]
      unfold ell
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [max_eq_left (by positivity),max_eq_left hm0.le]
      have h2 : m+b ≤ m*((M+1)/M) := by
        have : b ≤ m/M := (le_div_iff₀ hM).mpr (by linarith)
        have e : m*((M+1)/M) = m+m/M := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      calc _ ≤ ρ*(m*((M+1)/M))^2 := mul_le_mul_of_nonneg_left h3 hρ0.le
        _ = m^2*(ρ*(M+1)^2/M^2) := by field_simp
        _ ≤ m^2*1 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact (div_le_one (by positivity)).mpr hMρ
        _ = _ := mul_one _
    have hp := ell_pos (variance s (k*δ)/ρ) (m+b)
    calc _ ≤ Real.exp (α*(k*δ))*ell (variance s (k*δ)/ρ) (m+b) :=
          mul_le_mul (hdisc k) h1 (ell_pos _ _).le (Real.exp_pos _).le
      _ ≤ K*(Real.exp (α*(k*δ))*ell (variance s (k*δ)/ρ) (m+b)) :=
          le_mul_of_one_le_left (by positivity) hKone
      _ = _ := by simp only [U]; ring
  have hlast (m : ℝ) : Real.exp (a*(n*δ))*ell (variance s (n*δ)) m ≤ U n m := by
    rcases le_or_gt (m+b) c with h | h
    · exact hlow n le_rfl m h
    rcases le_or_gt (M*b) m with h' | h'
    · exact hhigh n le_rfl m h'
    have hKone : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
    have h1 : Real.exp (a*(n*δ)) ≤
        Real.exp (α*(n*δ))*ell (variance s (n*δ)/ρ) (m+b) := by
      rw [hellρ,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hnδ,max_eq_left (hc.trans h).le]
      have h2 : (m+b)^2 ≤ ((M+1)*b)^2 :=
        pow_le_pow_left₀ (hc.trans h).le (by linarith) 2
      have h3 : ρ*(m+b)^2/(2*S) ≤ ρ*((M+1)*b)^2/(2*S) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρ0.le) (by positivity)
      rw [hb2] at h3
      have h4 : variance s η = S := rfl
      rw [h4]
      linarith
    have hp := ell_pos (variance s (n*δ)/ρ) (m+b)
    calc _ ≤ Real.exp (a*(n*δ))*1 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact ell_le_one (hS.trans_le (hSv n le_rfl)) m
      _ ≤ Real.exp (α*(n*δ))*ell (variance s (n*δ)/ρ) (m+b) := by rw [mul_one]; exact h1
      _ ≤ K*(Real.exp (α*(n*δ))*ell (variance s (n*δ)/ρ) (m+b)) :=
          le_mul_of_one_le_left (by positivity) hKone
      _ = _ := by simp only [U]; ring
  have hgo (k : ℕ) (m : ℝ) (hk : k < n) :
      Real.exp (a*(k*δ))*ell (variance s (k*δ)) m ≤ U k m ∨
      (Integrable (fun z => U (k+1) (m+exposure (variance s (k*δ)) δ*z)) stdLaw ∧
       ∫ z, U (k+1) (m+exposure (variance s (k*δ)) δ*z) ∂stdLaw ≤ U k m) := by
    rcases le_or_gt (m+b) c with h | h
    · exact Or.inl (hlow k hk.le m h)
    right
    have hv := hS.trans_le (hSv k hk.le)
    have hv' := hS.trans_le (hSv (k+1) hk)
    have hvs : variance s (k*δ) ≤ s := variance_le hs (by positivity)
    have hvv : variance (variance s (k*δ)) δ = variance s ((k+1:ℕ)*δ) := grid_variance hs hδ.le k
    let v := variance s (k*δ)
    let v' := variance s ((k+1:ℕ)*δ)
    let σ := exposure v δ
    have hσ : σ^2 = v-v' := by
      have := exposure_sq hv hδ.le
      rw [hvv] at this
      exact this
    have hσv : v-v' = v*v'*δ := by
      have h1 := increment_clock (q := k*δ) hs (by positivity) hδ.le
      have e : (k:ℝ)*δ+δ = (k+1:ℕ)*δ := by push_cast; ring
      rw [e] at h1
      exact h1
    -- the equivalent posterior with variance r and extra precision t
    let r := v'/ρ+σ^2
    have hr : 0 < r := by positivity
    let t := ρ*v*δ/r
    have ht : 0 < t := by positivity
    have hrt : r*t = ρ*v*δ := by simp only [t]; field_simp
    have hrv : variance r t = v'/ρ := by
      unfold variance
      rw [hrt,div_eq_div_iff (by positivity) hρ0.ne']
      simp only [r]
      rw [hσ,hσv]
      field_simp
    have hrσ : exposure r t = σ := by
      have h1 : 0 ≤ σ := Real.sqrt_nonneg _
      unfold exposure
      rw [max_eq_left ht.le,hrv]
      simp only [r]
      rw [show v'/ρ+σ^2-v'/ρ = σ^2 by ring,Real.sqrt_sq h1]
    have hrle : r ≤ v/ρ := by
      simp only [r]
      rw [hσ,le_div_iff₀ hρ0,add_mul,div_mul_cancel₀ _ hρ0.ne']
      have h1 : 0 ≤ v-v' := by rw [← hσ]; exact sq_nonneg _
      have := mul_le_mul_of_nonneg_left hρ1.le h1
      linarith
    have hU (z : ℝ) : U (k+1) (m+exposure (variance s (k*δ)) δ*z) =
        (K*Real.exp (α*((k+1:ℕ)*δ)))*kernelLoss r (m+b) t z := by
      simp only [U]
      congr 1
      unfold kernelLoss ell
      rw [max_eq_left ht.le,hrσ,hrv]
      congr 4
      simp only [σ,v]
      ring_nf
    have hint : Integrable (kernelLoss r (m+b) t) stdLaw :=
      (integrable_const (μ := stdLaw) (1:ℝ)).mono' (kernel_measurable r (m+b) t)
        (Eventually.of_forall (kernel_bound hr (m+b) t))
    refine ⟨by simp_rw [hU]; exact hint.const_mul _,?_⟩
    simp_rw [hU]
    rw [integral_const_mul]
    have hu : 0 < m+b := hc.trans h
    have hfs := flat_step hr ht hu
    have hz : (zArg r (m+b) t)⁻¹ ≤ s/c*Real.sqrt δ := by
      unfold zArg
      rw [inv_div,div_eq_mul_inv,inv_div]
      have h1 : Real.sqrt t*r ≤ s*Real.sqrt δ := by
        have h2 : Real.sqrt t*r = Real.sqrt (t*r^2) := by
          rw [Real.sqrt_mul ht.le,Real.sqrt_sq hr.le]
        have h3 : s*Real.sqrt δ = Real.sqrt (s^2*δ) := by
          rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
        rw [h2,h3]
        apply Real.sqrt_le_sqrt
        have h4 : t*r^2 = r*ρ*v*δ := by
          calc _ = (r*t)*r := by ring
            _ = _ := by rw [hrt]; ring
        rw [h4]
        have h5 : r*ρ ≤ v := (le_div_iff₀ hρ0).mp hrle
        calc _ ≤ v*v*δ := by
              have := mul_le_mul_of_nonneg_right h5 (mul_pos hv hδ).le
              calc _ = r*ρ*(v*δ) := by ring
                _ ≤ v*(v*δ) := this
                _ = _ := by ring
          _ ≤ s*s*δ := by
              apply mul_le_mul_of_nonneg_right _ hδ.le
              exact mul_le_mul hvs hvs hv.le hs.le
          _ = _ := by ring
      calc Real.sqrt t*(r/(m+b)) = Real.sqrt t*r/(m+b) := by ring
        _ ≤ s*Real.sqrt δ/c := div_le_div₀ (by positivity) h1 hc h.le
        _ = _ := by ring
    have hz0 : 0 ≤ (zArg r (m+b) t)⁻¹ := by
      apply inv_nonneg.mpr
      unfold zArg
      positivity
    have hz3 : (zArg r (m+b) t)⁻¹^3 ≤ (s/c)^3*(Real.sqrt δ)^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hz0 hz 3
    have hroot : Real.sqrt (1+ρ*S*δ) ≤ rootA r t := by
      unfold rootA
      rw [hrt]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSv k hk.le) hρ0.le) hδ.le
      linarith
    have hrpos := root_pos hr ht
    have hfac : Real.exp (α*δ)*((1+(zArg r (m+b) t)⁻¹^3)/rootA r t) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one hrpos]
      calc _ ≤ Real.exp (α*δ)*(1+(s/c)^3*(Real.sqrt δ)^3) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            linarith
        _ ≤ _ := hn
        _ ≤ _ := hroot
    have hwt : weight r (m+b) ≤ ell (v/ρ) (m+b) := by
      rw [ell_high hu.le]
      unfold weight
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div]
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hexp : Real.exp (α*((k+1:ℕ)*δ)) = Real.exp (α*(k*δ))*Real.exp (α*δ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    change K*Real.exp (α*((k+1:ℕ)*δ))*avgLoss r (m+b) t ≤ _
    rw [hexp]
    have hw := weight_pos r (m+b)
    calc _ ≤ K*(Real.exp (α*(k*δ))*Real.exp (α*δ))*
          (weight r (m+b)*((1+(zArg r (m+b) t)⁻¹^3)/rootA r t)) :=
          mul_le_mul_of_nonneg_left hfs (by positivity)
      _ = K*Real.exp (α*(k*δ))*weight r (m+b)*
          (Real.exp (α*δ)*((1+(zArg r (m+b) t)⁻¹^3)/rootA r t)) := by ring
      _ ≤ K*Real.exp (α*(k*δ))*weight r (m+b)*1 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ K*Real.exp (α*(k*δ))*ell (v/ρ) (m+b) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hwt (by positivity)
      _ = _ := rfl
  have hmain := gridLoss_upper hs hδ.le U n hlast hgo n 0 0 (by omega)
  have hstart : U 0 0 < 1 := by
    simp only [U,Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,mul_one,zero_add,hv0]
    have h1 := hellρ 0 0
    simp only [Nat.cast_zero,zero_mul,hv0,zero_add] at h1
    rw [h1,← Real.exp_add,Real.exp_lt_one_iff,max_eq_left hb.le]
    have h2 : ρ*c^2/(2*S) ≤ ρ*b^2/(4*s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : s ≤ 2*S := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ρ*b^2 by positivity)
      simp only [c]
      linarith
    have h5 : ρ*b^2/(4*s) < ρ*b^2/(2*s) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      linarith
    linarith
  rw [ell_low le_rfl]
  refine (minLoss_le_grid hs hδ a 0 n).trans_lt (lt_of_le_of_lt ?_ hstart)
  simpa [hv0] using hmain

/-- Proposition 4 at a fixed amount of information, for the recursion value. -/
theorem stopping_geometry {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (2*a < s → (∀ m : ℝ, 0 ≤ m → minLoss a s m < ell s m) ∧
      ∃ β : ℝ, β < 0 ∧ (∀ m, minLoss a s m = ell s m ↔ m ≤ β) ∧
        (∀ m, β < m → minLoss a s m < ell s m) ∧
        -Real.sqrt (s^4*(1/(2*a)-1/s)/(2*a*(2*a))) ≤ β) ∧
    (s ≤ 2*a → ∀ m : ℝ, minLoss a s m = ell s m) := by
  refine ⟨fun hsa => ?_,fun h m => stop_after_horizon hs h m⟩
  have hup (m : ℝ) (hm : 0 ≤ m) : minLoss a s m < ell s m := by
    rcases hm.eq_or_lt with h | h
    · rw [← h]
      exact continue_at_threshold hs ha hsa
    · exact continue_above hs hsa h
  refine ⟨hup,?_⟩
  let T := 1/(2*a)-1/s
  have hT : 0 < T := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hsa)
  have hST : variance s T = 2*a := by
    have h := precision hs hT.le
    have h2 : 1/variance s T = 1/(2*a) := by rw [h]; simp only [T]; ring
    have h3 := variance_pos hs hT.le
    rw [div_eq_div_iff h3.ne' (by positivity)] at h2
    linarith
  let d := Real.sqrt (s^4*T/(2*a*(2*a)))
  have hd0 : 0 < s^4*T/(2*a*(2*a)) := by positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hd0
  have hstop : minLoss a s (-d) = ell s (-d) := by
    apply stop_low hs ha hT hST.le hd
    rw [hST,Real.sq_sqrt hd0.le]
    apply le_of_eq
    field_simp
  let E := {m : ℝ | m ≤ 0 ∧ minLoss a s m = ell s m}
  have hE : IsClosed E := by
    have h1 : E = Iic 0 ∩ {m : ℝ | (s,m) ∈
        {p : ℝ × ℝ | 0 < p.1 ∧ minLoss a p.1 p.2 < ell p.1 p.2}}ᶜ := by
      ext m
      simp only [E,mem_setOf_eq,mem_inter_iff,mem_Iic,mem_compl_iff,not_and,not_lt]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h1,fun _ => h2.ge⟩
      · rintro ⟨h1,h2⟩
        exact ⟨h1,le_antisymm (minLoss_le_ell hs a m) (h2 hs)⟩
    rw [h1]
    exact isClosed_Iic.inter
      (((continuation_open a).preimage (by fun_prop : Continuous fun m : ℝ => (s,m))).isClosed_compl)
  have hEne : E.Nonempty := ⟨-d,by linarith,hstop⟩
  have hEb : BddAbove E := ⟨0,fun _ h => h.1⟩
  have hmem : sSup E ∈ E := hE.csSup_mem hEne hEb
  have hβ : sSup E < 0 := by
    rcases hmem.1.eq_or_lt with h | h
    · exfalso
      have := hup 0 le_rfl
      rw [h] at hmem
      exact this.ne hmem.2
    · exact h
  have hiff (m : ℝ) : minLoss a s m = ell s m ↔ m ≤ sSup E := by
    constructor
    · intro h
      have hm : m ≤ 0 := by
        by_contra! hn
        exact (hup m hn.le).ne h
      exact le_csSup hEb ⟨hm,h⟩
    · intro h
      apply le_antisymm (minLoss_le_ell hs a m)
      have h1 := minLoss_antitone hs a h
      rw [hmem.2,ell_low hmem.1] at h1
      exact (ell_le_one hs m).trans h1
  refine ⟨sSup E,hβ,hiff,?_,le_csSup hEb ⟨by linarith,hstop⟩⟩
  intro m hm
  exact lt_of_le_of_ne (minLoss_le_ell hs a m) (fun h => hm.not_ge ((hiff m).mp h))

end IA
