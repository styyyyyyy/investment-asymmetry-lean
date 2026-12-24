import IA.Objective

/-! Bounded investment, fixed investment and unrestricted investment (Section 4 and OA.5).
With an investment cap W the exponential loss from stopping is capEll l v m with l = γW.
A change of drift maps the region above the cap to the region below the threshold. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-- γ times the optimal capped investment. -/
def capHold (l v m : ℝ) : ℝ := min l (max (m/v) 0)

/-- Exponential loss under the optimal capped investment. -/
def capEll (l v m : ℝ) : ℝ := Real.exp (-(capHold l v m*m-(capHold l v m)^2*v/2))

/-- Loss from investing at the cap. -/
def fullLoss (l v m : ℝ) : ℝ := Real.exp (-l*m+l^2*v/2)

theorem capHold_bounds {l : ℝ} (hl : 0 ≤ l) (v m : ℝ) : 0 ≤ capHold l v m ∧ capHold l v m ≤ l :=
  ⟨le_min hl (le_max_right _ _),min_le_left _ _⟩

/-- The capped investment is optimal among feasible investments. -/
theorem capHold_optimal {l v : ℝ} (hv : 0 < v) (m : ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ l) : u*m-u^2*v/2 ≤ capHold l v m*m-(capHold l v m)^2*v/2 := by
  unfold capHold
  rcases le_total m 0 with h | h
  · have h1 : m/v ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hv.le
    rw [max_eq_right h1,min_eq_right (hu0.trans hu)]
    have := mul_nonpos_of_nonneg_of_nonpos hu0 h
    have : 0 ≤ u^2*v/2 := by positivity
    linarith
  · rw [max_eq_left (div_nonneg h hv.le)]
    have e : m = v*(m/v) := by field_simp
    generalize m/v = k at e
    subst e
    rcases le_total l k with h1 | h1
    · rw [min_eq_left h1]
      have h2 : 0 ≤ (l-u)*(2*k-l-u)*v/2 := by
        have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 2*k-l-u)) hv.le
        linarith
      linarith
    · rw [min_eq_right h1]
      have h2 : 0 ≤ (k-u)^2*v/2 := by positivity
      linarith

theorem capEll_pos (l v m : ℝ) : 0 < capEll l v m := Real.exp_pos _

theorem capEll_le_one {l v : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (m : ℝ) : capEll l v m ≤ 1 := by
  have h := capHold_optimal hv m (le_refl (0:ℝ)) hl
  apply Real.exp_le_one_iff.mpr
  norm_num at h
  linarith

theorem capEll_antitone {l v : ℝ} (hl : 0 ≤ l) (hv : 0 < v) : Antitone (capEll l v) := by
  intro m n h
  apply Real.exp_le_exp.mpr
  have hb := capHold_bounds hl v m
  have h1 := capHold_optimal hv n hb.1 hb.2
  have h2 := mul_le_mul_of_nonneg_left h hb.1
  linarith

/-- The cap can only raise the loss from stopping. -/
theorem ell_le_capEll {l v : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (m : ℝ) : ell v m ≤ capEll l v m := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hb := (capHold_bounds hl v m).1
  generalize capHold l v m = u at hb
  have h1 := mul_le_mul_of_nonneg_left (le_max_left m 0) hb
  have h2 : (max m 0)^2/(2*v)-(u*max m 0-u^2*v/2) = (max m 0-u*v)^2/(2*v) := by
    field_simp
    ring
  have h3 : 0 ≤ (max m 0-u*v)^2/(2*v) := by positivity
  linarith

/-- Below the cap threshold the two losses agree. -/
theorem capEll_low {l v m : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (h : m ≤ l*v) :
    capEll l v m = ell v m := by
  unfold capEll ell capHold
  congr 2
  rcases le_total m 0 with h1 | h1
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h1 hv.le),min_eq_right hl,max_eq_right h1]
    ring
  · rw [max_eq_left (div_nonneg h1 hv.le),min_eq_right ((div_le_iff₀ hv).mpr h),max_eq_left h1]
    field_simp
    ring

theorem capEll_high {l v m : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (h : l*v ≤ m) :
    capEll l v m = fullLoss l v m := by
  have hm : 0 ≤ m := (mul_nonneg hl hv.le).trans h
  unfold capEll fullLoss capHold
  rw [max_eq_left (div_nonneg hm hv.le),min_eq_left ((le_div_iff₀ hv).mpr h)]
  congr 1
  ring

/-- Relative to investing at the cap, the optimized loss is a reflected uncapped loss. -/
theorem capEll_reflect {l v : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (m : ℝ) :
    fullLoss l v m*ell v (l*v-m) ≤ capEll l v m := by
  rcases le_total (l*v) m with h | h
  · rw [capEll_high hl hv h,ell_low (by linarith),mul_one]
  · refine le_trans ?_ (ell_le_capEll hl hv m)
    unfold fullLoss ell
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [max_eq_left (by linarith : 0 ≤ l*v-m)]
    have h1 : -l*m+l^2*v/2+-((l*v-m)^2/(2*v)) = -(m^2/(2*v)) := by
      field_simp
      ring
    rw [h1]
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases le_total m 0 with h2 | h2
    · rw [max_eq_right h2]
      norm_num
      positivity
    · rw [max_eq_left h2]

theorem capEll_class {l : ℝ} (hl : 0 ≤ l) : LossClass (capEll l) := by
  refine ⟨?_,fun v m _ => (capEll_pos l v m).le,fun v m hv => capEll_le_one hl hv m,
    fun v hv => capEll_antitone hl hv⟩
  have h : ContinuousOn (fun p : ℝ × ℝ => capHold l p.1 p.2) goodState := by
    unfold capHold
    apply ContinuousOn.inf continuousOn_const
    apply ContinuousOn.sup _ continuousOn_const
    exact continuousOn_snd.div continuousOn_fst (fun p hp => ne_of_gt hp)
  unfold capEll
  exact (((h.mul continuousOn_snd).sub (((h.pow 2).mul continuousOn_fst).div_const 2)).neg).rexp

def capGrid (l a δ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => capEll l
  | n+1 => fun s m => min (capEll l s m) (stepLoss a δ (capGrid l a δ n) s m)

theorem capGrid_class {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) (a : ℝ) (n : ℕ) :
    LossClass (capGrid l a δ n) := by
  induction n with
  | zero => exact capEll_class hl
  | succ n ih =>
    refine ⟨?_,?_,?_,?_⟩
    · exact ContinuousOn.inf (capEll_class hl).cont (ih.step_cont hδ a)
    · exact fun s m hs => le_min (capEll_pos l s m).le (ih.step_nonneg hs hδ a m)
    · exact fun s m hs => (min_le_left _ _).trans (capEll_le_one hl hs m)
    · exact fun s hs => (capEll_antitone hl hs).min (ih.step_anti hs hδ a)

theorem capGrid_le (l a δ : ℝ) (n : ℕ) (s m : ℝ) : capGrid l a δ n s m ≤ capEll l s m := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

/-- Exponential change of drift for the standard normal law. -/
theorem normal_tilt (c : ℝ) (f : ℝ → ℝ) :
    ∫ z, Real.exp (-c*z-c^2/2)*f z ∂stdLaw = ∫ z, f (z-c) ∂stdLaw := by
  unfold stdLaw
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1:NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (one_ne_zero : (1:NNReal) ≠ 0)]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun z => gaussianPDFReal 0 1 z • f (z-c)) c]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change phi z*(Real.exp (-c*z-c^2/2)*f z) = phi (z+c)*f (z+c-c)
  have e : Real.exp (-((z+c)^2)/2) = Real.exp (-(z^2)/2)*Real.exp (-c*z-c^2/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [add_sub_cancel_right,phi_formula,phi_formula,e]
  ring

/-- Waiting under the capped loss reflects to waiting below the threshold. -/
theorem full_step {l v δ : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ 1) (m : ℝ) :
    ∫ z, fullLoss l (variance v δ) (m+exposure v δ*z)*
      f (l*variance v δ-(m+exposure v δ*z)) ∂stdLaw =
    fullLoss l v m*∫ z, f (l*v-m+exposure v δ*z) ∂stdLaw := by
  have hσ := exposure_sq hv hδ
  generalize exposure v δ = σ at hσ
  have h1 (z : ℝ) : fullLoss l (variance v δ) (m+σ*z)*f (l*variance v δ-(m+σ*z)) =
      fullLoss l v m*(Real.exp (-(l*σ)*z-(l*σ)^2/2)*f (l*variance v δ-(m+σ*z))) := by
    unfold fullLoss
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    have : variance v δ = v-σ^2 := by linarith
    rw [this]
    ring
  simp_rw [h1]
  rw [integral_const_mul,normal_tilt (l*σ) (fun z => f (l*variance v δ-(m+σ*z)))]
  congr 1
  have h2 (z : ℝ) : l*variance v δ-(m+σ*(z-l*σ)) = l*v-m+0*0+(-σ)*z := by
    have : variance v δ = v-σ^2 := by linarith
    rw [this]
    ring
  simp_rw [h2]
  have h3 := gaussian_compose hf hb (p := 0) (q := -σ) (r := σ) (by ring) (l*v-m)
  simpa using h3

theorem capGrid_ge_uncapped {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) (a : ℝ) (n : ℕ) :
    ∀ v m, 0 < v → gridLoss a δ n v m ≤ capGrid l a δ n v m := by
  induction n with
  | zero => exact fun v m hv => ell_le_capEll hl hv m
  | succ n ih =>
    intro v m hv
    exact min_le_min (ell_le_capEll hl hv m)
      (stepLoss_mono (gridLoss_class hδ a n) (capGrid_class hl hδ a n) hv hδ le_rfl ih m)

theorem capGrid_ge_reflected {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ) (a : ℝ) (n : ℕ) :
    ∀ v m, 0 < v → fullLoss l v m*gridLoss a δ n v (l*v-m) ≤ capGrid l a δ n v m := by
  induction n with
  | zero => exact fun v m hv => capEll_reflect hl hv m
  | succ n ih =>
    intro v m hv
    have hM : 0 < fullLoss l v m := Real.exp_pos _
    have hv' := variance_pos hv hδ
    have hc := gridLoss_class hδ a n
    have hcc := capGrid_class hl hδ a n
    rw [gridLoss,mul_min_of_nonneg _ _ hM.le]
    refine min_le_min (capEll_reflect hl hv m) ?_
    have h1 := full_step (l := l) hv hδ (hc.cont_mean hv')
      (fun x => by rw [abs_of_nonneg (hc.nonneg _ x hv')]; exact hc.le_one _ x hv') m
    unfold stepLoss
    rw [mul_left_comm,← h1]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (hc.nonneg _ _ hv')
    · exact hcc.integrable hv' _ _
    · exact Eventually.of_forall fun z => ih _ _ hv'

/-! ### Rules in continuous time -/

def capRule {Ω : Type*} (l a s m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp (a*τ w)*capEll l (variance s (τ w)) (m+Y (τ w) w)

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ℝ m₀} {l s a : ℝ} {Y : ℝ → Ω → ℝ}

theorem capRule_measurable (hY : LearningProcess μ F s Y) {τ : Ω → ℝ} (h : Measurable τ)
    (l a m : ℝ) : Measurable (capRule l a s m Y τ) := by
  have h1 : Measurable (Function.uncurry Y) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun w => hY.paths w) (fun t => (hY.measurable t).stronglyMeasurable)).measurable
  have h2 : Measurable (fun w => Y (τ w) w) := h1.comp (h.prodMk measurable_id)
  unfold capRule capEll capHold variance
  fun_prop

theorem capRule_nonneg (l a s m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) :
    0 ≤ capRule l a s m Y τ w := (mul_pos (Real.exp_pos _) (capEll_pos _ _ _)).le

theorem capRule_le (hl : 0 ≤ l) (hs : 0 < s) (ha : 0 ≤ a) {τ : Ω → ℝ} {T : ℝ} {w : Ω}
    (h0 : 0 ≤ τ w) (hT : τ w ≤ T) (m : ℝ) (Y : ℝ → Ω → ℝ) :
    capRule l a s m Y τ w ≤ Real.exp (a*T) := by
  have h1 := capEll_le_one hl (variance_pos hs h0) (m+Y (τ w) w)
  calc _ ≤ Real.exp (a*τ w)*1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT ha)

variable [IsProbabilityMeasure μ]

theorem capRule_integrable (hl : 0 ≤ l) (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    Integrable (capRule l a s m Y τ) μ := by
  apply (integrable_const (Real.exp (a*T))).mono'
    (capRule_measurable hY h.measurable l a m).aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (capRule_nonneg _ _ _ _ _ _ _)]
  exact capRule_le hl hs ha (h.nonneg w) (hT w) m Y

/-- One recursion step for the process, on a current event. -/
theorem cap_process_step (hl : 0 ≤ l) (hY : LearningProcess μ F s Y) (hs : 0 < s) {δ : ℝ} (hδ : 0 ≤ δ)
    (k j : ℕ) {A : Set Ω} (hA : MeasurableSet[F (k*δ)] A) (a m : ℝ) :
    ∫ w in A, Real.exp (a*((k+1:ℕ)*δ))*
      capGrid l a δ j (variance s ((k+1:ℕ)*δ)) (m+Y ((k+1:ℕ)*δ) w) ∂μ =
    ∫ w in A, Real.exp (a*(k*δ))*
      stepLoss a δ (capGrid l a δ j) (variance s (k*δ)) (m+Y (k*δ) w) ∂μ := by
  have hk : 0 ≤ (k:ℝ)*δ := by positivity
  have hcast : ((k+1:ℕ):ℝ)*δ = k*δ+δ := by push_cast; ring
  have hv : 0 < variance s ((k+1:ℕ)*δ) := variance_pos hs (by positivity)
  have hc := capGrid_class hl hδ a j
  have h := freeze hY hs hk (show (k:ℝ)*δ ≤ (k+1:ℕ)*δ by rw [hcast]; linarith)
    (hc.cont_mean hv) (fun x => by rw [abs_of_nonneg (hc.nonneg _ _ hv)]; exact hc.le_one _ _ hv)
    hA m
  have hd : ((k+1:ℕ):ℝ)*δ-k*δ = δ := by rw [hcast]; ring
  rw [hd] at h
  rw [integral_const_mul,h,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have he : Real.exp (a*((k+1:ℕ)*δ)) = Real.exp (a*(k*δ))*Real.exp (a*δ) := by
    rw [← Real.exp_add,hcast,mul_add]
  simp only [stepLoss]
  rw [grid_variance hs hδ k,he,mul_assoc]

/-- No grid rule beats the recursion, on any current event. -/
theorem cap_grid_rule_bound (hl : 0 ≤ l) (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) {δ : ℝ}
    (hδ : 0 < δ) {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) (n : ℕ) :
    ∀ j k, k+j = n → ∀ A : Set Ω, MeasurableSet[F (k*δ)] A →
      (∀ w ∈ A, ∃ i : ℕ, k ≤ i ∧ i ≤ n ∧ τ w = i*δ) →
      ∫ w in A, Real.exp (a*(k*δ))*capGrid l a δ j (variance s (k*δ)) (m+Y (k*δ) w) ∂μ ≤
      ∫ w in A, capRule l a s m Y τ w ∂μ := by
  have hint := capRule_integrable hl hY hs ha h hT m
  intro j
  induction j with
  | zero =>
    intro k hk A hA hgrid
    have hA' : MeasurableSet A := F.le _ _ hA
    apply le_of_eq
    apply setIntegral_congr_fun hA'
    intro w hw
    obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
    have : i = k := by omega
    subst this
    simp only [capRule,h3,capGrid]
  | succ j ih =>
    intro k hk A hA hgrid
    have hS : MeasurableSet[F (k*δ)] {w | τ w ≤ k*δ} := h.adapted _
    have hS' : MeasurableSet {w | τ w ≤ k*δ} := F.le _ _ hS
    have hA' : MeasurableSet A := F.le _ _ hA
    have hA2 : MeasurableSet[F (k*δ)] (A \ {w | τ w ≤ k*δ}) := hA.diff hS
    have hv : 0 < variance s (k*δ) := variance_pos hs (by positivity)
    have hc := capGrid_class hl hδ.le a (j+1)
    have hi1 := class_process_integrable hc hY hv (k*δ) m (Real.exp (a*(k*δ)))
    rw [← integral_inter_add_diff hS' hi1.integrableOn,
      ← integral_inter_add_diff hS' hint.integrableOn]
    apply add_le_add
    · apply setIntegral_mono_on hi1.integrableOn hint.integrableOn (hA'.inter hS')
      rintro w ⟨hw,hw2⟩
      obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
      have h4 : (i:ℝ)*δ ≤ k*δ := by rw [← h3]; exact hw2
      have h5 : (i:ℝ) ≤ k := le_of_mul_le_mul_right h4 hδ
      have h6 : i = k := le_antisymm (by exact_mod_cast h5) h1
      subst h6
      simp only [capRule,h3]
      exact mul_le_mul_of_nonneg_left (capGrid_le _ _ _ _ _ _) (Real.exp_pos _).le
    · have hstepint : Integrable (fun w => Real.exp (a*(k*δ))*
          stepLoss a δ (capGrid l a δ j) (variance s (k*δ)) (m+Y (k*δ) w)) μ := by
        have hcj := capGrid_class hl hδ.le a j
        apply Integrable.const_mul
        apply (integrable_const (Real.exp (a*δ))).mono'
        · apply Measurable.aestronglyMeasurable
          have : Continuous (stepLoss a δ (capGrid l a δ j) (variance s (k*δ))) := by
            have h1 : Continuous (fun x : ℝ => ((variance s (k*δ),x) : ℝ × ℝ)) := by fun_prop
            exact (hcj.step_cont hδ.le a).comp_continuous h1 (fun _ => hv)
          exact this.measurable.comp (measurable_const.add (hY.measurable _))
        · refine Eventually.of_forall fun w => ?_
          rw [Real.norm_eq_abs,abs_of_nonneg (hcj.step_nonneg hv hδ.le a _)]
          have hvv := variance_pos hv hδ.le
          apply mul_le_of_le_one_right (Real.exp_pos _).le
          calc _ ≤ ∫ _z : ℝ, (1:ℝ) ∂stdLaw :=
                integral_mono (hcj.integrable hvv _ _) (integrable_const _)
                  (fun z => hcj.le_one _ _ hvv)
            _ = 1 := by simp
      calc _ ≤ ∫ w in A \ {w | τ w ≤ k*δ}, Real.exp (a*(k*δ))*
            stepLoss a δ (capGrid l a δ j) (variance s (k*δ)) (m+Y (k*δ) w) ∂μ := by
            apply integral_mono hi1.integrableOn hstepint.integrableOn
            intro w
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = _ := (cap_process_step hl hY hs hδ.le k j hA2 a m).symm
        _ ≤ _ := by
            apply ih (k+1) (by omega)
            · apply F.mono _ _ hA2
              push_cast
              nlinarith
            · rintro w ⟨hw,hw2⟩
              obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
              refine ⟨i,?_,h2,h3⟩
              rcases h1.eq_or_lt with h4 | h4
              · exfalso
                apply hw2
                change τ w ≤ k*δ
                rw [h3,h4]
              · exact h4

/-- A uniform lower bound on grid recursions bounds every bounded rule. -/
theorem cap_rule_lower (hl : 0 ≤ l) (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) {L : ℝ}
    (hL : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, L ≤ capGrid l a δ n s m) :
    L ≤ ∫ w, capRule l a s m Y τ w ∂μ := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by simp only [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := by
    simp only [δ]
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hup (n : ℕ) (w : Ω) : roundUp (δ n) τ w ≤ T+1 := by
    linarith [(roundUp_bounds (hδ n) (h.nonneg w)).2,hT w,hδ1 n]
  have hconv : Tendsto (fun n => ∫ w, capRule l a s m Y (roundUp (δ n) τ) w ∂μ) atTop
      (𝓝 (∫ w, capRule l a s m Y τ w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (a*(T+1)))
    · exact fun n => (capRule_measurable hY (roundUp_rule (hδ n) h).measurable l a m).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (capRule_nonneg _ _ _ _ _ _ _)]
      exact capRule_le hl hs ha ((roundUp_rule (hδ n) h).nonneg w) (hup n w) m Y
    · refine Eventually.of_forall fun w => ?_
      have ht := roundUp_tendsto hδ hlim (h.nonneg w)
      have hv := variance_pos hs (h.nonneg w)
      have hvar : ContinuousAt (variance s) (τ w) := by
        have : 1+s*τ w ≠ 0 := by have := mul_nonneg hs.le (h.nonneg w); positivity
        unfold variance
        fun_prop (disch := assumption)
      have hpair : Tendsto (fun n => ((variance s (roundUp (δ n) τ w),
          m+Y (roundUp (δ n) τ w) w) : ℝ × ℝ)) atTop
          (𝓝 (variance s (τ w),m+Y (τ w) w)) :=
        (hvar.tendsto.comp ht).prodMk_nhds
          ((((hY.paths w).tendsto _).comp ht).const_add m)
      have hell := ((capEll_class hl).cont.continuousAt (goodState_open.mem_nhds
        (show ((variance s (τ w),m+Y (τ w) w) : ℝ × ℝ) ∈ goodState from hv))).tendsto.comp hpair
      exact ((Real.continuous_exp.tendsto _).comp (ht.const_mul a)).mul hell
  apply ge_of_tendsto hconv
  refine Eventually.of_forall fun n => ?_
  let N := ⌊(T+1)/δ n⌋₊+1
  have hb := cap_grid_rule_bound hl hY hs ha (hδ n) (roundUp_rule (hδ n) h) (hup n) m N N 0
    (by omega) univ MeasurableSet.univ ?_
  · simp only [Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,one_mul,setIntegral_univ,
      hY.start,add_zero] at hb
    have hv0 : variance s 0 = s := by simp [variance]
    rw [hv0,integral_const,probReal_univ,one_smul] at hb
    exact (hL (δ n) (hδ n) N).trans hb
  · intro w _
    refine ⟨⌊τ w/δ n⌋₊+1,Nat.zero_le _,?_,rfl⟩
    apply Nat.succ_le_succ
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith [hT w]) (hδ n).le

/-- Stopping is optimal at the current state under an investment cap. -/
def CapStops (μ : Measure Ω) (F : Filtration ℝ m₀) (l a s m : ℝ) (Y : ℝ → Ω → ℝ) : Prop :=
  ∀ τ : Ω → ℝ, IsRule F τ → (∃ T : ℝ, ∀ w, τ w ≤ T) →
    capEll l s m ≤ ∫ w, capRule l a s m Y τ w ∂μ

/-- Some rule strictly improves on stopping under an investment cap. -/
def CapContinues (μ : Measure Ω) (F : Filtration ℝ m₀) (l a s m : ℝ) (Y : ℝ → Ω → ℝ) : Prop :=
  ∃ τ : Ω → ℝ, IsRule F τ ∧ (∃ T : ℝ, ∀ w, τ w ≤ T) ∧
    ∫ w, capRule l a s m Y τ w ∂μ < capEll l s m

/-- D in Section 4, written with a = γRc and T = q̄ - q. -/
def stopWidth (s a : ℝ) : ℝ := Real.sqrt (s^4*(1/(2*a)-1/s)/(2*a*(2*a)))

theorem low_grid_one {δ m : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s) (hδ : 0 < δ)
    (hm : m ≤ -stopWidth s a) (n : ℕ) : 1 ≤ gridLoss a δ n s m := by
  obtain ⟨β,h0,h1,_,h3⟩ := ((stopping_geometry hs ha).1 hsa).2
  have h4 : minLoss a s m = ell s m := (h1 m).mpr (hm.trans h3)
  have h5 : m ≤ 0 := by
    have : 0 ≤ stopWidth s a := Real.sqrt_nonneg _
    linarith
  rw [ell_low h5] at h4
  rw [← h4]
  exact minLoss_le_grid hs hδ a m n

/-- Bounded investment: the DM stops at x ≤ R - D and at x ≥ B + D before the information
limit, and at every belief from the limit onward. -/
theorem capped_stops (hl : 0 < l) (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {m : ℝ} (h : (2*a < s ∧ (m ≤ -stopWidth s a ∨ l*s+stopWidth s a ≤ m)) ∨ s ≤ 2*a) :
    CapStops μ F l a s m Y := by
  rintro τ hτ ⟨T,hT⟩
  apply cap_rule_lower hl.le hY hs ha.le hτ hT m
  intro δ hδ n
  have hD : 0 ≤ stopWidth s a := Real.sqrt_nonneg _
  have hls : 0 < l*s := mul_pos hl hs
  have hM : 0 < fullLoss l s m := Real.exp_pos _
  rcases h with ⟨hsa,h | h⟩ | hsa
  · rw [capEll_low hl.le hs (by linarith),ell_low (by linarith)]
    exact (low_grid_one hs ha hsa hδ h n).trans (capGrid_ge_uncapped hl.le hδ.le a n s m hs)
  · rw [capEll_high hl.le hs (by linarith)]
    refine le_trans ?_ (capGrid_ge_reflected hl.le hδ.le a n s m hs)
    exact le_mul_of_one_le_right hM.le (low_grid_one hs ha hsa hδ (by linarith) n)
  · have hstop (x : ℝ) : ell s x ≤ gridLoss a δ n s x := by
      rw [← stop_after_horizon hs hsa x]
      exact minLoss_le_grid hs hδ a x n
    rcases le_total m (l*s) with h | h
    · rw [capEll_low hl.le hs h]
      exact (hstop m).trans (capGrid_ge_uncapped hl.le hδ.le a n s m hs)
    · rw [capEll_high hl.le hs h]
      refine le_trans ?_ (capGrid_ge_reflected hl.le hδ.le a n s m hs)
      have h1 := hstop (l*s-m)
      rw [ell_low (by linarith)] at h1
      exact le_mul_of_one_le_right hM.le h1

/-- Loss from waiting a deterministic amount under the cap. -/
theorem capped_wait (hl : 0 ≤ l) (hY : LearningProcess μ F s Y) (hs : 0 < s) {t : ℝ}
    (ht : 0 ≤ t) (a m : ℝ) :
    ∫ w, capRule l a s m Y (fun _ => t) w ∂μ = stepLoss a t (capEll l) s m := by
  have hv := variance_pos hs ht
  have h1 := freeze hY hs le_rfl ht ((capEll_class hl).cont_mean hv)
    (fun y => by rw [abs_of_pos (capEll_pos _ _ _)]; exact capEll_le_one hl hv y)
    (A := univ) MeasurableSet.univ m
  have hv0 : variance s 0 = s := by simp [variance]
  simp only [Measure.restrict_univ,hY.start,add_zero,hv0,sub_zero,integral_const,probReal_univ,
    one_smul] at h1
  unfold capRule stepLoss
  rw [integral_const_mul,h1]

/-- Bounded investment: strict continuation for R < x < B before the information limit. -/
theorem capped_continues (hl : 0 < l) (hY : LearningProcess μ F s Y) (hs : 0 < s)
    (hsa : 2*a < s) {m : ℝ} (hm : 0 < m) (hml : m < l*s) : CapContinues μ F l a s m Y := by
  -- choose a level strictly between m and the cap threshold
  let g := (l*s-m)/2
  have hg : 0 < g := by simp only [g]; linarith
  -- excess of the capped over the uncapped loss after a short wait
  have hexc (t : ℝ) (ht : 0 < t) (hbt : l*s-g ≤ l*variance s t) :
      stepLoss a t (capEll l) s m ≤ waitLoss s m a t+Real.exp (a*t)*(3*(s^2*t)^2/g^4) := by
    have hv := variance_pos hs ht.le
    have hσ := exposure_sq hs ht.le
    have hσt : (exposure s t)^2 ≤ s^2*t := by
      rw [hσ]
      have := clock_bound hs le_rfl ht.le
      simpa [variance] using this
    rw [← step_ell ht.le]
    unfold stepLoss
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have i4 : Integrable (fun z : ℝ => (exposure s t)^4/g^4*z^4) stdLaw :=
      (std_pow_integrable 4).const_mul _
    have i0 := ell_class.integrable hv m (exposure s t)
    calc _ ≤ ∫ z, (ell (variance s t) (m+exposure s t*z)+(exposure s t)^4/g^4*z^4) ∂stdLaw := by
          apply integral_mono ((capEll_class hl.le).integrable hv _ _) (i0.add i4)
          intro z
          change capEll l (variance s t) (m+exposure s t*z) ≤
            ell (variance s t) (m+exposure s t*z)+(exposure s t)^4/g^4*z^4
          have hz4 : 0 ≤ (exposure s t)^4/g^4*z^4 := by positivity
          rcases le_total (m+exposure s t*z) (l*variance s t) with h | h
          · rw [capEll_low hl.le hv h]
            linarith
          · have h1 : g ≤ exposure s t*z := by
              have : l*s-m = 2*g := by simp only [g]; ring
              linarith
            have h2 := pow_le_pow_left₀ hg.le h1 4
            have h3 : 1 ≤ (exposure s t)^4/g^4*z^4 := by
              rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,← mul_pow]
              exact h2
            have h4 := capEll_le_one hl.le hv (m+exposure s t*z)
            have h5 := ell_pos (variance s t) (m+exposure s t*z)
            linarith
      _ = _ := by rw [integral_add i0 i4,integral_const_mul,std_moment_four]
      _ ≤ _ := by
          have h1 : (exposure s t)^4 ≤ (s^2*t)^2 := by
            calc _ = ((exposure s t)^2)^2 := by ring
              _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hσt 2
          have h2 : (exposure s t)^4/g^4*3 ≤ 3*(s^2*t)^2/g^4 := by
            rw [div_mul_eq_mul_div]
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
          linarith
  -- the gain from a short wait is of first order in t
  have hw : 0 < weight s m := weight_pos s m
  let κ := (s/2-a)*weight s m/2
  have hκ : 0 < κ := by
    have : 0 < s/2-a := by linarith
    positivity
  have hslope : Tendsto (waitSlope s m a) (𝓝[>] 0) (𝓝 (-(2*κ))) := by
    have h1 := slope_right_cases hs m a
    rw [if_pos hm,ell_avgLoss,ell_high hm.le] at h1
    have e : a*weight s m-s*weight s m/2 = -(2*κ) := by simp only [κ]; ring
    rwa [e] at h1
  have hneg : {x | waitSlope s m a x < -κ} ∈ 𝓝[>] (0:ℝ) :=
    hslope.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨η,hη,hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hη0 : 0 < η := hη
  have hwait (t : ℝ) (ht : 0 < t) (htη : t < η) : waitLoss s m a t ≤ ell s m-κ*t := by
    have hanti : AntitoneOn (fun x => waitLoss s m a x+κ*x) (Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact ((wait_cont hs m a).add (by fun_prop)).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact ((wait_deriv hs hx.1 m a).add
          ((hasDerivAt_id x).const_mul κ)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1 := ((wait_deriv hs hx.1 m a).add ((hasDerivAt_id x).const_mul κ)).deriv
        change deriv (fun x => waitLoss s m a x+κ*x) x = _ at h1
        rw [h1]
        have h2 : waitSlope s m a x < -κ := hη' ⟨hx.1,hx.2.trans htη⟩
        linarith
    have h1 := hanti ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht.le
    have h2 : waitLoss s m a 0 = ell s m := by simp [waitLoss,ell_avgLoss]
    simp only [h2,mul_zero,add_zero] at h1
    linarith
  -- pick t small enough for all requirements
  have hvc : Tendsto (fun t => l*variance s t) (𝓝[>] 0) (𝓝 (l*s)) := by
    have hc : ContinuousAt (variance s) 0 := by unfold variance; fun_prop (disch := simp)
    have := (hc.continuousWithinAt (s := Ioi 0)).tendsto.const_mul l
    simpa [variance] using this
  have hsmall : Tendsto (fun t : ℝ => Real.exp (a*t)*(3*s^4*t/g^4)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Real.exp (a*t)*(3*s^4*t/g^4)) := by fun_prop
    have := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    simpa using this
  have hE : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hL : ∀ᶠ t in 𝓝[>] (0:ℝ), t < η := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη0)
  obtain ⟨t,ht,htη,h1,h2⟩ := (hE.and (hL.and ((hvc.eventually
    (Ioi_mem_nhds (show l*s-g < l*s by linarith))).and
    (hsmall.eventually (Iio_mem_nhds hκ))))).exists
  refine ⟨fun _ => t,IsRule.const ht.le,⟨t,fun _ => le_rfl⟩,?_⟩
  rw [capped_wait hl.le hY hs ht.le,capEll_low hl.le hs hml.le]
  have h3 := hexc t ht (le_of_lt h1)
  have h4 := hwait t ht htη
  have h2' : Real.exp (a*t)*(3*s^4*t/g^4) < κ := h2
  have h5 : Real.exp (a*t)*(3*(s^2*t)^2/g^4) = Real.exp (a*t)*(3*s^4*t/g^4)*t := by ring
  rw [h5] at h3
  have h6 := mul_lt_mul_of_pos_right h2' ht
  linarith

/-- The asymmetric range D ≤ z < γs_qW: stop at R - z, continue at R + z. -/
theorem capped_asymmetry (hl : 0 < l) (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) {z : ℝ} (hz : 0 < z) (h1 : stopWidth s a ≤ z) (h2 : z < l*s) :
    CapStops μ F l a s (-z) Y ∧ CapContinues μ F l a s z Y :=
  ⟨capped_stops hl hY hs ha (Or.inl ⟨hsa,Or.inl (by linarith)⟩),
    capped_continues hl hY hs hsa hz h2⟩

end

/-- The asymmetric range is nonempty close to the information limit. -/
theorem capped_range_nonempty {s l a : ℝ} (hl : 0 < l) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) :
    ∀ᶠ q in 𝓝[<] (limitQ s a), stopWidth (variance s q) a < l*variance s q := by
  obtain ⟨hQ,heQ,hvQ⟩ := limitQ_active hs ha hsa
  let f := fun q : ℝ => l*variance s q-
    Real.sqrt ((variance s q)^4*(1/(2*a)-(1/s+q))/(2*a*(2*a)))
  have hc : ContinuousAt f (limitQ s a) := by
    have h1 : 1+s*limitQ s a ≠ 0 := by positivity
    have hv : ContinuousAt (variance s) (limitQ s a) := by
      unfold variance
      fun_prop (disch := assumption)
    exact (continuousAt_const.mul hv).sub
      ((((hv.pow 4).mul (by fun_prop)).div_const _).sqrt)
  have h0 : 0 < f (limitQ s a) := by
    have : 1/(2*a)-(1/s+limitQ s a) = 0 := by rw [heQ]; ring
    simp only [f,this,hvQ,mul_zero,zero_div,Real.sqrt_zero,sub_zero]
    positivity
  have h1 := hc.continuousWithinAt (s := Iio (limitQ s a)) |>.eventually (Ioi_mem_nhds h0)
  have h2 : ∀ᶠ q in 𝓝[<] (limitQ s a), 0 < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hQ)
  filter_upwards [h1,h2] with q hq hq0
  have hq' : 0 < f q := hq
  unfold stopWidth
  rw [precision hs hq0.le]
  exact sub_pos.mp hq'

/-! ### Fixed and unrestricted investment -/

/-- A fixed investment has a loss that is a martingale before sampling costs, so its
normalized drift is -γRc. -/
theorem fixed_investment_step {v δ : ℝ} (l : ℝ) (hv : 0 < v) (hδ : 0 ≤ δ) (m : ℝ) :
    ∫ z, fullLoss l (variance v δ) (m+exposure v δ*z) ∂stdLaw = fullLoss l v m := by
  have h := full_step (l := l) hv hδ (f := fun _ => 1) continuous_const (by simp) m
  simpa using h

/-- With w = 0 or w = W the DM is indifferent at x = R + γs_qW/2. -/
theorem fixed_indifference {l : ℝ} (hl : 0 < l) (v m : ℝ) :
    fullLoss l v m = 1 ↔ m = l*v/2 := by
  unfold fullLoss
  rw [Real.exp_eq_one_iff]
  constructor
  · intro h
    have h1 : l*(m-l*v/2) = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_left hl.ne']
  · rintro rfl
    ring

/-- With unrestricted investment, waiting δ multiplies the loss by
exp(aδ)/√(1+vδ) at every belief. -/
theorem unrestricted_wait {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (a m : ℝ) :
    Real.exp (a*δ)*∫ z, weight (variance v δ) (m+exposure v δ*z) ∂stdLaw =
      (Real.exp (a*δ)/rootA v δ)*weight v m := by
  rw [(uncensored_step hv hδ m).2]
  ring

/-- Before the information limit an unrestricted DM strictly gains by continuing to it,
at every belief. After it every wait is weakly worse. -/
theorem unrestricted_policy {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    (2*a < v → ∀ m : ℝ, Real.exp (a*limitQ v a)*
      ∫ z, weight (variance v (limitQ v a)) (m+exposure v (limitQ v a)*z) ∂stdLaw < weight v m) ∧
    (v ≤ 2*a → ∀ δ m : ℝ, 0 < δ → weight v m ≤
      Real.exp (a*δ)*∫ z, weight (variance v δ) (m+exposure v δ*z) ∂stdLaw) := by
  constructor
  · intro h m
    obtain ⟨hQ,_,hvQ⟩ := limitQ_active hv ha h
    have hr := root_pos hv hQ
    rw [unrestricted_wait hv hQ]
    apply mul_lt_of_lt_one_left (weight_pos _ _)
    rw [div_lt_one hr]
    have hp : 0 < 1+v*limitQ v a := by positivity
    have h1 : rootA v (limitQ v a) = Real.exp (Real.log (1+v*limitQ v a)/2) := by
      rw [← Real.log_sqrt hp.le,Real.exp_log (show 0 < Real.sqrt (1+v*limitQ v a) from hr)]
      rfl
    rw [h1,Real.exp_lt_exp]
    have h2 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp)
      (by
        intro he
        have : 1+v*limitQ v a = 1 := inv_eq_one.mp he
        have := mul_pos hv hQ
        linarith)
    rw [Real.log_inv] at h2
    have h3 : 2*a*limitQ v a = 1-(1+v*limitQ v a)⁻¹ := by
      rw [← hvQ]
      unfold variance
      field_simp
      ring
    linarith
  · intro h δ m hδ
    have hr := root_pos hv hδ
    rw [unrestricted_wait hv hδ]
    apply le_mul_of_one_le_left (weight_pos _ _).le
    rw [one_le_div hr]
    have hp : 0 < 1+v*δ := by positivity
    have h1 : rootA v δ = Real.exp (Real.log (1+v*δ)/2) := by
      rw [← Real.log_sqrt hp.le,Real.exp_log (show 0 < Real.sqrt (1+v*δ) from hr)]
      rfl
    rw [h1,Real.exp_le_exp]
    have h2 := Real.log_le_sub_one_of_pos hp
    have h3 := mul_le_mul_of_nonneg_right h hδ.le
    linarith

/-- Constant cost of delay, Section 4. -/
theorem delay_limit {γ R c d ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    γ*R*(c*(ρ*t)+d*t) = γ*R*(c+d/ρ)*(ρ*t) := by
  rw [delay hρ]
  ring

end IA
