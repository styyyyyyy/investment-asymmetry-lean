import IA.Paper
import Mathlib.MeasureTheory.Function.Floor

/-! First contact of value and exercise payoff attains the value.
The value process is a submartingale of losses. It is right-continuous along a path.
Near-optimal rules cannot stop much before first contact. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-! ### Regularity in the belief -/

theorem ell_lipschitz {v : ℝ} (hv : 0 < v) (m n : ℝ) :
    ell v m ≤ ell v n+|m-n|/Real.sqrt v := by
  have hr := Real.sqrt_pos.mpr hv
  have hr2 := Real.sq_sqrt hv.le
  let f := fun y : ℝ => Real.exp (-(y^2/(2*v)))
  have hd (y : ℝ) : HasDerivAt f (-(y/v)*Real.exp (-(y^2/(2*v)))) y := by
    have h1 : HasDerivAt (fun y : ℝ => -(y^2/(2*v))) (-(y/v)) y := by
      convert (((hasDerivAt_id y).pow 2).div_const (2*v)).neg using 1
      simp only [id_eq]
      field_simp
      norm_num
      ring
    convert h1.exp using 1
    ring
  have hb (y : ℝ) : ‖deriv f y‖ ≤ 1/Real.sqrt v := by
    rw [(hd y).deriv,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_div,
      abs_of_pos hv]
    have h1 := Real.add_one_le_exp (y^2/(2*v))
    have h2 : |y|/Real.sqrt v ≤ y^2/(2*v)+1 := by
      have h3 : y^2/(2*v)+1-|y|/Real.sqrt v = ((|y|/Real.sqrt v-1)^2+1)/2 := by
        have e : y^2/(2*v) = (|y|/Real.sqrt v)^2/2 := by
          rw [div_pow,sq_abs,hr2]
          ring
        rw [e]
        ring
      have : 0 ≤ ((|y|/Real.sqrt v-1)^2+1)/2 := by positivity
      linarith
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h4 : |y|/v = |y|/Real.sqrt v*(1/Real.sqrt v) := by
      rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt hv.le]
    rw [h4,mul_comm]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := univ)
    (fun y _ => (hd y).differentiableAt) (fun y _ => hb y) convex_univ
    (mem_univ (max n 0)) (mem_univ (max m 0))
  have h5 : |max m 0-max n 0| ≤ |m-n| := abs_max_sub_max_le_abs m n 0
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h6 := (le_abs_self _).trans h
  have h7 := mul_le_mul_of_nonneg_left h5 (one_div_pos.mpr hr).le
  have h8 : ell v m-ell v n = f (max m 0)-f (max n 0) := rfl
  have h9 : 1/Real.sqrt v*|m-n| = |m-n|/Real.sqrt v := by ring
  linarith

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ m₀} {s a : ℝ} {Y : ℝ → Ω → ℝ}

theorem IsRule.min {τ ρ : Ω → ℝ} (h : IsRule F τ) (k : IsRule F ρ) :
    IsRule F (fun w => min (τ w) (ρ w)) := by
  refine ⟨fun w => le_min (h.nonneg w) (k.nonneg w),fun t => ?_⟩
  have he : {w | Min.min (τ w) (ρ w) ≤ t} = {w | τ w ≤ t} ∪ {w | ρ w ≤ t} := by
    ext w
    simp
  rw [he]
  exact (h.adapted t).union (k.adapted t)

theorem IsRule.const {t : ℝ} (ht : 0 ≤ t) : IsRule F (fun _ : Ω => t) := by
  refine ⟨fun _ => ht,fun u => ?_⟩
  by_cases h : t ≤ u <;> simp [h]

theorem roundUp_tendsto {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    {τ : Ω → ℝ} {w : Ω} (h : 0 ≤ τ w) :
    Tendsto (fun n => roundUp (δ n) τ w) atTop (𝓝 (τ w)) := by
  have h1 : Tendsto (fun n => τ w+δ n) atTop (𝓝 (τ w)) := by
    simpa using hlim.const_add (τ w)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => (roundUp_bounds (hδ n) h).1.le) (fun n => (roundUp_bounds (hδ n) h).2)

theorem ruleLoss_tendsto (hY : LearningProcess μ F s Y) (hs : 0 < s) (m : ℝ)
    {τ : Ω → ℝ} {w : Ω} (h : 0 ≤ τ w) {r : ℕ → Ω → ℝ}
    (ht : Tendsto (fun n => r n w) atTop (𝓝 (τ w))) :
    Tendsto (fun n => ruleLoss a s m Y (r n) w) atTop (𝓝 (ruleLoss a s m Y τ w)) := by
  have hv := variance_pos hs h
  have hvar : ContinuousAt (variance s) (τ w) := by
    have : 1+s*τ w ≠ 0 := by have := mul_nonneg hs.le h; positivity
    unfold variance
    fun_prop (disch := assumption)
  have hpair : Tendsto (fun n => ((variance s (r n w),m+Y (r n w) w) : ℝ × ℝ)) atTop
      (𝓝 (variance s (τ w),m+Y (τ w) w)) :=
    (hvar.tendsto.comp ht).prodMk_nhds ((((hY.paths w).tendsto _).comp ht).const_add m)
  have hell := (ell_cont.continuousAt (goodState_open.mem_nhds
    (show ((variance s (τ w),m+Y (τ w) w) : ℝ × ℝ) ∈ goodState from hv))).tendsto.comp hpair
  exact ((Real.continuous_exp.tendsto _).comp (ht.const_mul a)).mul hell

/-- Bounded convergence for losses along convergent bounded rules, on an event. -/
theorem ruleLoss_integral_tendsto (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a)
    (m : ℝ) {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) {r : ℕ → Ω → ℝ}
    (hr : ∀ n, IsRule F (r n)) (hT : ∀ n w, r n w ≤ T)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => r n w) atTop (𝓝 (τ w))) (A : Set Ω) :
    Tendsto (fun n => ∫ w in A, ruleLoss a s m Y (r n) w ∂μ) atTop
      (𝓝 (∫ w in A, ruleLoss a s m Y τ w ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (a*T))
  · exact fun n => (ruleLoss_measurable hY (hr n).measurable a m).aestronglyMeasurable
  · exact integrable_const _
  · refine fun n => Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (ruleLoss_nonneg _ _ _ _ _ _)]
    exact ruleLoss_le hs ha ((hr n).nonneg w) (hT n w) m Y
  · filter_upwards [ae_restrict_of_ae ht] with w hw
    exact ruleLoss_tendsto hY hs m (h.nonneg w) hw

/-- After the information limit, stopping at the limit is at least as good on every
event known by then. -/
theorem stop_at_limit_event (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {u : ℝ} (hu : 0 ≤ u) (hQ : variance s u ≤ 2*a) {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ)
    (hT : ∀ w, τ w ≤ T) (m : ℝ) {A : Set Ω} (hA : MeasurableSet[F u] A)
    (hAu : ∀ w ∈ A, u ≤ τ w) :
    ∫ w in A, Real.exp (a*u)*ell (variance s u) (m+Y u w) ∂μ ≤
      ∫ w in A, ruleLoss a s m Y τ w ∂μ := by
  obtain ⟨δ,k,hδ,hδ1,hlim,hkδ⟩ : ∃ (δ : ℕ → ℝ) (k : ℕ → ℕ), (∀ n, 0 < δ n) ∧
      (∀ n, δ n ≤ u+1) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ n, (k n:ℝ)*δ n = u := by
    rcases hu.eq_or_lt with h0 | h0
    · refine ⟨fun n => 1/((n:ℝ)+1),fun _ => 0,fun n => by positivity,fun n => ?_,
        tendsto_one_div_add_atTop_nhds_zero_nat,fun n => by simp [← h0]⟩
      rw [← h0,zero_add,div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · refine ⟨fun n => u/((n:ℝ)+1),fun n => n+1,fun n => by positivity,fun n => ?_,?_,fun n => ?_⟩
      · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : u/((n:ℝ)+1) ≤ u := div_le_self h0.le (by linarith)
        linarith
      · simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u
      · push_cast
        field_simp
  have hup (n : ℕ) (w : Ω) : roundUp (δ n) τ w ≤ T+(u+1) := by
    linarith [(roundUp_bounds (hδ n) (h.nonneg w)).2,hT w,hδ1 n]
  have hconv := ruleLoss_integral_tendsto hY hs ha.le m h
    (fun n => roundUp_rule (hδ n) h) hup
    (Eventually.of_forall fun w => roundUp_tendsto hδ hlim (h.nonneg w)) A
  apply ge_of_tendsto hconv
  refine Eventually.of_forall fun n => ?_
  let N := ⌊(T+(u+1))/δ n⌋₊+1+k n
  have hA' : MeasurableSet[F ((k n:ℝ)*δ n)] A := by rw [hkδ n]; exact hA
  have hb := grid_rule_bound hY hs ha.le (hδ n) (roundUp_rule (hδ n) h) (hup n) m N
    (⌊(T+(u+1))/δ n⌋₊+1) (k n) (by omega) A hA' ?_
  · rw [hkδ n] at hb
    refine le_trans ?_ hb
    apply integral_mono (class_process_integrable ell_class hY (variance_pos hs hu) u m _).integrableOn
      (class_process_integrable (gridLoss_class (hδ n).le a _) hY (variance_pos hs hu) u m
        _).integrableOn
    intro w
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← stop_after_horizon (variance_pos hs hu) hQ]
    exact minLoss_le_grid (variance_pos hs hu) (hδ n) a _ _
  · intro w hw
    refine ⟨⌊τ w/δ n⌋₊+1,?_,?_,rfl⟩
    · have h1 : (k n:ℝ) ≤ τ w/δ n := by
        rw [le_div_iff₀ (hδ n),hkδ n]
        exact hAu w hw
      have h2 : k n ≤ ⌊τ w/δ n⌋₊ := Nat.le_floor h1
      omega
    · have h1 : ⌊τ w/δ n⌋₊ ≤ ⌊(T+(u+1))/δ n⌋₊ :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hT w]) (hδ n).le)
      omega

/-- Truncation at the information limit cannot raise the loss. -/
theorem truncate_rule (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    ∫ w, ruleLoss a s m Y (fun w => min (τ w) (limitQ s a)) w ∂μ ≤
      ∫ w, ruleLoss a s m Y τ w ∂μ := by
  let Q := limitQ s a
  have hQ0 := limitQ_nonneg s a
  let A := {w | τ w ≤ Q}
  have hA : MeasurableSet[F Q] A := h.adapted Q
  have hA' : MeasurableSet A := F.le _ _ hA
  have hr := h.min (IsRule.const (F := F) hQ0)
  have i1 := ruleLoss_integrable hY hs ha.le hr (T := Q) (fun w => min_le_right _ _) m
  have i2 := ruleLoss_integrable hY hs ha.le h hT m
  rw [← integral_add_compl hA' i1,← integral_add_compl hA' i2]
  apply add_le_add
  · apply le_of_eq
    apply setIntegral_congr_fun hA'
    intro w hw
    have h1 : min (τ w) (limitQ s a) = τ w := min_eq_left hw
    simp only [ruleLoss,h1]
  · refine le_trans (le_of_eq ?_) (stop_at_limit_event hY hs ha hQ0 (limitQ_variance hs ha) h hT m
      hA.compl (fun w hw => (not_le.mp (show ¬ τ w ≤ Q from hw)).le))
    apply setIntegral_congr_fun hA'.compl
    intro w hw
    have h1 : min (τ w) (limitQ s a) = limitQ s a := min_eq_right (not_le.mp (show ¬ τ w ≤ Q from hw)).le
    simp only [ruleLoss,h1]

/-- The value is Lipschitz in the belief. -/
theorem minLoss_lipschitz (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m n : ℝ) :
    minLoss a s m ≤ minLoss a s n+
      Real.exp (a*limitQ s a)/Real.sqrt (variance s (limitQ s a))*|m-n| := by
  let K := Real.exp (a*limitQ s a)/Real.sqrt (variance s (limitQ s a))
  have hQ0 := limitQ_nonneg s a
  have hS := variance_pos hs hQ0
  have h1 : minLoss a s m-K*|m-n| ≤ minLoss a s n := by
    apply (value_is_infimum hY hs ha.le n).2
    rintro _ ⟨τ,hτ,⟨T,hT⟩,rfl⟩
    have hr := hτ.min (IsRule.const (F := F) hQ0)
    have hrQ : ∀ w, min (τ w) (limitQ s a) ≤ limitQ s a := fun w => min_le_right _ _
    have h2 := truncate_rule hY hs ha hτ hT n
    have h3 := rule_lower hY hs ha.le hr hrQ m
    have h4 : ∫ w, ruleLoss a s m Y (fun w => min (τ w) (limitQ s a)) w ∂μ ≤
        ∫ w, (ruleLoss a s n Y (fun w => min (τ w) (limitQ s a)) w+K*|m-n|) ∂μ := by
      apply integral_mono (ruleLoss_integrable hY hs ha.le hr hrQ m)
        ((ruleLoss_integrable hY hs ha.le hr hrQ n).add (integrable_const _))
      intro w
      let t := min (τ w) (limitQ s a)
      have ht0 : 0 ≤ t := hr.nonneg w
      have htQ : t ≤ limitQ s a := hrQ w
      have hv := variance_pos hs ht0
      have h5 := ell_lipschitz hv (m+Y t w) (n+Y t w)
      have h6 : m+Y t w-(n+Y t w) = m-n := by ring
      rw [h6] at h5
      have h7 : |m-n|/Real.sqrt (variance s t) ≤ |m-n|/Real.sqrt (variance s (limitQ s a)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hS)
          (Real.sqrt_le_sqrt (variance_anti hs ht0 htQ))
      have h8 : Real.exp (a*t) ≤ Real.exp (a*limitQ s a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htQ ha.le)
      have h9 : 0 ≤ |m-n|/Real.sqrt (variance s (limitQ s a)) := by positivity
      change Real.exp (a*t)*ell (variance s t) (m+Y t w) ≤
        Real.exp (a*t)*ell (variance s t) (n+Y t w)+K*|m-n|
      calc _ ≤ Real.exp (a*t)*(ell (variance s t) (n+Y t w)+
            |m-n|/Real.sqrt (variance s (limitQ s a))) :=
            mul_le_mul_of_nonneg_left (h5.trans (by linarith)) (Real.exp_pos _).le
        _ ≤ _ := by
            rw [mul_add]
            have := mul_le_mul_of_nonneg_right h8 h9
            have e : K*|m-n| = Real.exp (a*limitQ s a)*
                (|m-n|/Real.sqrt (variance s (limitQ s a))) := by simp only [K]; ring
            linarith
    rw [integral_add (ruleLoss_integrable hY hs ha.le hr hrQ n) (integrable_const _),
      integral_const,probReal_univ,one_smul] at h4
    linarith
  linarith

theorem minLoss_continuous (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) :
    Continuous (minLoss a s) := by
  let K := Real.exp (a*limitQ s a)/Real.sqrt (variance s (limitQ s a))
  have hK : 0 ≤ K := by positivity
  rw [Metric.continuous_iff]
  intro m ε hε
  refine ⟨ε/(K+1),by positivity,fun n hn => ?_⟩
  rw [Real.dist_eq] at hn ⊢
  have h1 := minLoss_lipschitz hY hs ha n m
  have h2 := minLoss_lipschitz hY hs ha m n
  rw [abs_sub_comm m n] at h2
  rw [lt_div_iff₀ (by positivity)] at hn
  have h3 : K*|n-m| < ε := by
    have := abs_nonneg (n-m)
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-! ### Dynamic programming -/

/-- Waiting k grid steps is feasible. -/
theorem wait_many {a δ : ℝ} (hδ : 0 ≤ δ) (n k : ℕ) : ∀ v m : ℝ, 0 < v →
    gridLoss a δ (n+k) v m ≤ Real.exp (a*(k*δ))*
      ∫ z, gridLoss a δ n (variance v (k*δ)) (m+exposure v (k*δ)*z) ∂stdLaw := by
  induction k with
  | zero =>
    intro v m hv
    have h1 : variance v 0 = v := by simp [variance]
    have h2 : exposure v 0 = 0 := by simp [exposure,variance]
    simp [h1,h2]
  | succ k ih =>
    intro v m hv
    have hv1 := variance_pos hv hδ
    have hkδ : 0 ≤ (k:ℝ)*δ := by positivity
    have hcast : ((k+1:ℕ):ℝ)*δ = δ+k*δ := by push_cast; ring
    have hc := gridLoss_class hδ a n
    have hvv : 0 < variance v (δ+k*δ) := variance_pos hv (add_nonneg hδ hkδ)
    have hr : (exposure v (δ+k*δ))^2 = (exposure v δ)^2+(exposure (variance v δ) (k*δ))^2 := by
      rw [exposure_sq hv (add_nonneg hδ hkδ),exposure_sq hv hδ,exposure_sq hv1 hkδ,update hv hδ hkδ]
      ring
    have hcomp := gaussian_compose (hc.cont_mean hvv)
      (fun x => by rw [abs_of_nonneg (hc.nonneg _ x hvv)]; exact hc.le_one _ x hvv) hr m
    have hexp : Real.exp (a*((k+1:ℕ)*δ)) = Real.exp (a*δ)*Real.exp (a*(k*δ)) := by
      rw [← Real.exp_add,hcast,mul_add]
    have h1 : gridLoss a δ (n+(k+1)) v m ≤ stepLoss a δ (gridLoss a δ (n+k)) v m := min_le_right _ _
    refine h1.trans ?_
    rw [hexp,hcast,mul_assoc,← hcomp]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun z => (gridLoss_class hδ a (n+k)).nonneg _ _ hv1
    · apply Integrable.const_mul
      apply (integrable_const (μ := stdLaw) (1:ℝ)).mono'
      · apply Continuous.aestronglyMeasurable
        apply continuous_of_dominated (bound := fun _ => (1:ℝ))
        · exact fun x => (hc.integrable hvv _ _).aestronglyMeasurable
        · refine fun x => Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs,abs_of_nonneg (hc.nonneg _ _ hvv)]
          exact hc.le_one _ _ hvv
        · exact integrable_const _
        · exact Eventually.of_forall fun y => (hc.cont_mean hvv).comp (by fun_prop)
      · refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => hc.nonneg _ _ hvv)]
        calc _ ≤ ∫ _y : ℝ, (1:ℝ) ∂stdLaw :=
              integral_mono (hc.integrable hvv _ _) (integrable_const _)
                (fun y => hc.le_one _ _ hvv)
          _ = 1 := by simp
    · refine Eventually.of_forall fun z => ?_
      have h2 := ih (variance v δ) (m+exposure v δ*z) hv1
      rw [update hv hδ hkδ] at h2
      exact h2

/-- Dyadic grids reach the value at every belief. -/
theorem dyadic_limit (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) {r : ℝ}
    (hr : 0 < r) (m : ℝ) :
    Tendsto (fun j : ℕ => gridLoss a (r/2^j) (j*2^j) s m) atTop (𝓝 (minLoss a s m)) := by
  let δ := fun j : ℕ => r/2^j
  have hδ (j : ℕ) : 0 < δ j := by simp only [δ]; positivity
  have hδr (j : ℕ) : δ j ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul r
    rw [mul_zero] at h1
    refine h1.congr fun j => ?_
    simp only [δ]
    rw [one_div,inv_pow,div_eq_mul_inv]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hglb := value_is_infimum hY hs ha m
  obtain ⟨_,⟨τ,hτ,⟨T,hT⟩,rfl⟩,_,hlt⟩ := hglb.exists_between
    (show minLoss a s m < minLoss a s m+ε by linarith)
  have hup (j : ℕ) (w : Ω) : roundUp (δ j) τ w ≤ T+r := by
    linarith [(roundUp_bounds (hδ j) (hτ.nonneg w)).2,hT w,hδr j]
  have hconv := ruleLoss_integral_tendsto hY hs ha m hτ (fun j => roundUp_rule (hδ j) hτ) hup
    (Eventually.of_forall fun w => roundUp_tendsto hδ hlim (hτ.nonneg w)) univ
  simp only [setIntegral_univ] at hconv
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hconv.eventually (Iio_mem_nhds hlt))
  obtain ⟨J2,hJ2⟩ := exists_nat_ge ((T+r)/r)
  refine ⟨max J J2,fun j hj => ?_⟩
  have h1 : ∫ w, ruleLoss a s m Y (roundUp (δ j) τ) w ∂μ < minLoss a s m+ε :=
    hJ j ((le_max_left _ _).trans hj)
  have hb := grid_rule_bound hY hs ha (hδ j) (roundUp_rule (hδ j) hτ) (hup j) m (j*2^j)
    (j*2^j) 0 (by omega) univ MeasurableSet.univ ?_
  · simp only [Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,one_mul,setIntegral_univ,
      hY.start,add_zero] at hb
    have hv0 : variance s 0 = s := by simp [variance]
    rw [hv0,integral_const,probReal_univ,one_smul] at hb
    have h2 := minLoss_le_grid hs (hδ j) a m (j*2^j)
    rw [Real.dist_eq,abs_lt]
    constructor
    · change -ε < gridLoss a (δ j) (j*2^j) s m-_
      linarith
    · change gridLoss a (δ j) (j*2^j) s m-_ < ε
      linarith
  · intro w _
    refine ⟨⌊τ w/δ j⌋₊+1,Nat.zero_le _,?_,rfl⟩
    have h3 := hup j w
    unfold roundUp at h3
    have h4 : ((T+r)/r) ≤ (j:ℝ) := hJ2.trans (by exact_mod_cast (le_max_right _ _).trans hj)
    rw [div_le_iff₀ hr] at h4
    have h5 : ((⌊τ w/δ j⌋₊+1:ℕ):ℝ)*δ j ≤ ((j*2^j:ℕ):ℝ)*δ j := by
      refine h3.trans (h4.trans (le_of_eq ?_))
      simp only [δ]
      push_cast
      field_simp
    exact_mod_cast le_of_mul_le_mul_right h5 (hδ j)

/-- Value today is at most the expected value after waiting r. -/
theorem value_wait (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) {r : ℝ}
    (hr : 0 < r) (m : ℝ) :
    minLoss a s m ≤ Real.exp (a*r)*
      ∫ z, minLoss a (variance s r) (m+exposure s r*z) ∂stdLaw := by
  have hv := variance_pos hs hr.le
  have hY' := hY.shift hs hr.le
  have h1 : Tendsto (fun j : ℕ => ∫ z, gridLoss a (r/2^j) (j*2^j) (variance s r)
      (m+exposure s r*z) ∂stdLaw) atTop
      (𝓝 (∫ z, minLoss a (variance s r) (m+exposure s r*z) ∂stdLaw)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun j => ((gridLoss_class (by positivity) a _).integrable hv _ _).aestronglyMeasurable
    · exact integrable_const _
    · refine fun j => Eventually.of_forall fun z => ?_
      have hc := gridLoss_class (show (0:ℝ) ≤ r/2^j by positivity) a (j*2^j)
      rw [Real.norm_eq_abs,abs_of_nonneg (hc.nonneg _ _ hv)]
      exact hc.le_one _ _ hv
    · exact Eventually.of_forall fun z => dyadic_limit hY' hv ha.le hr _
  apply ge_of_tendsto (h1.const_mul (Real.exp (a*r)))
  refine Eventually.of_forall fun j => ?_
  have h2 := wait_many (a := a) (show (0:ℝ) ≤ r/2^j by positivity) (j*2^j) (2^j) s m hs
  have h3 : ((2^j:ℕ):ℝ)*(r/2^j) = r := by push_cast; field_simp
  rw [h3] at h2
  exact (minLoss_le_grid hs (show 0 < r/2^j by positivity) a m _).trans h2

/-! ### The value process -/

/-- Discounted value along a path. -/
def valueLoss (a s m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp (a*τ w)*minLoss a (variance s (τ w)) (m+Y (τ w) w)

theorem minLoss_le_one {v : ℝ} (hv : 0 < v) (a m : ℝ) : minLoss a v m ≤ 1 :=
  (minLoss_le_ell hv a m).trans (ell_le_one hv m)

/-- Right-continuity of the value in elapsed information, jointly with the belief. -/
theorem minLoss_right_tendsto (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ)
    {r x : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 m)) :
    Tendsto (fun n => minLoss a (variance s (r n)) (x n)) atTop (𝓝 (minLoss a s m)) := by
  have hv0 : variance s 0 = s := by simp [variance]
  have hvc : ContinuousAt (variance s) 0 := by unfold variance; fun_prop (disch := simp)
  have hvt : Tendsto (fun n => variance s (r n)) atTop (𝓝 s) := by
    have := hvc.tendsto.comp hr0
    rwa [hv0] at this
  let C := Real.exp (a*limitQ s a)/Real.sqrt (variance s (limitQ s a+1))
  have hC : 0 ≤ C := by positivity
  have hQ0 := limitQ_nonneg s a
  have hlip : ∀ᶠ n in atTop, ∀ y z, minLoss a (variance s (r n)) y ≤
      minLoss a (variance s (r n)) z+C*|y-z| := by
    filter_upwards [hr0.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with n hn y z
    have hn1 : r n < 1 := hn
    have hv := variance_pos hs (hr n).le
    refine (minLoss_lipschitz (hY.shift hs (hr n).le) hv ha y z).trans ?_
    have h1 : limitQ (variance s (r n)) a ≤ limitQ s a := by
      unfold limitQ horizon
      apply max_le_max _ le_rfl
      rw [precision hs (hr n).le]
      linarith [hr n]
    have h2 : variance s (limitQ s a+1) ≤
        variance (variance s (r n)) (limitQ (variance s (r n)) a) := by
      rw [update hs (hr n).le (limitQ_nonneg _ _)]
      exact variance_anti hs (add_nonneg (hr n).le (limitQ_nonneg _ _)) (by linarith)
    have h3 : Real.exp (a*limitQ (variance s (r n)) a)/
        Real.sqrt (variance (variance s (r n)) (limitQ (variance s (r n)) a)) ≤ C := by
      apply div_le_div₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ha.le))
        (Real.sqrt_pos.mpr (variance_pos hs (by linarith))) (Real.sqrt_le_sqrt h2)
    have := mul_le_mul_of_nonneg_right h3 (abs_nonneg (y-z))
    linarith
  -- upper bound from openness of strict sublevel sets
  have hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      minLoss a (variance s (r n)) (x n) < minLoss a s m+ε := by
    intro ε hε
    obtain ⟨δ,hδ,k,hk⟩ := minLoss_lt (show minLoss a s m < minLoss a s m+ε by linarith)
    have hg := (gridLoss_class hδ.le a k).cont.continuousAt
      (goodState_open.mem_nhds (show ((s,m) : ℝ × ℝ) ∈ goodState from hs))
    have h1 := hg.tendsto.comp (hvt.prodMk_nhds hx)
    filter_upwards [h1.eventually (Iio_mem_nhds hk)] with n hn
    exact (minLoss_le_grid (variance_pos hs (hr n).le) hδ a (x n) k).trans_lt hn
  -- lower bound from one wait
  let M := ∫ z : ℝ, |z| ∂stdLaw
  have hiz : Integrable (fun z : ℝ => |z|) stdLaw := by
    simpa using (std_pow_integrable 1).abs
  have hlow : ∀ᶠ n in atTop, minLoss a s m ≤ Real.exp (a*r n)*
      (minLoss a (variance s (r n)) (x n)+C*(|m-x n|+exposure s (r n)*M)) := by
    filter_upwards [hlip] with n hn
    have hv := variance_pos hs (hr n).le
    have hσ : 0 ≤ exposure s (r n) := Real.sqrt_nonneg _
    refine (value_wait hY hs ha (hr n) m).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hi : Integrable (fun z => minLoss a (variance s (r n)) (x n)+
        C*(|m-x n|+exposure s (r n)*|z|)) stdLaw :=
      (integrable_const _).add (((integrable_const _).add (hiz.const_mul _)).const_mul _)
    calc _ ≤ ∫ z, minLoss a (variance s (r n)) (x n)+
          C*(|m-x n|+exposure s (r n)*|z|) ∂stdLaw := by
          apply integral_mono_of_nonneg _ hi
          · refine Eventually.of_forall fun z => (hn _ (x n)).trans ?_
            have h1 : |m+exposure s (r n)*z-x n| ≤ |m-x n|+exposure s (r n)*|z| := by
              have h2 := abs_add_le (m-x n) (exposure s (r n)*z)
              rw [abs_mul,abs_of_nonneg hσ] at h2
              have h3 : m+exposure s (r n)*z-x n = m-x n+exposure s (r n)*z := by ring
              rw [h3]
              exact h2
            have := mul_le_mul_of_nonneg_left h1 hC
            simp only
            linarith
          · exact Eventually.of_forall fun z => minLoss_nonneg hv a _
      _ = _ := by
          have i1 : Integrable (fun z : ℝ => |m-x n|+exposure s (r n)*|z|) stdLaw :=
            (integrable_const _).add (hiz.const_mul _)
          rw [integral_add (integrable_const _) (i1.const_mul C),integral_const_mul,
            integral_add (integrable_const _) (hiz.const_mul _),integral_const_mul]
          simp [M]
  have hexpo : Tendsto (fun n => exposure s (r n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (s-variance s (r n))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hvt.const_sub s)
      simpa using this
    refine h1.congr fun n => ?_
    unfold exposure
    rw [max_eq_left (hr n).le]
  have herr : Tendsto (fun n => C*(|m-x n|+exposure s (r n)*M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |m-x n|) atTop (𝓝 0) := by
      have := (hx.const_sub m).abs
      simpa using this
    simpa using (h1.add (hexpo.mul_const M)).const_mul C
  have hexp : Tendsto (fun n => Real.exp (-(a*r n))*minLoss a s m) atTop (𝓝 (minLoss a s m)) := by
    have h1 := (Real.continuous_exp.tendsto _).comp ((hr0.const_mul a).neg)
    have h2 := h1.mul_const (minLoss a s m)
    simpa using h2
  have hlower : Tendsto (fun n => Real.exp (-(a*r n))*minLoss a s m-
      C*(|m-x n|+exposure s (r n)*M)) atTop (𝓝 (minLoss a s m)) := by
    simpa using hexp.sub herr
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 := hlower.eventually (Ioi_mem_nhds (show minLoss a s m-ε < minLoss a s m by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and ((hupper ε hε).and hlow))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨g1,g2,g3⟩ := hN n hn.le
  have g1' : minLoss a s m-ε < Real.exp (-(a*r n))*minLoss a s m-
      C*(|m-x n|+exposure s (r n)*M) := g1
  have g4 : Real.exp (-(a*r n))*minLoss a s m ≤
      minLoss a (variance s (r n)) (x n)+C*(|m-x n|+exposure s (r n)*M) := by
    have h2 := mul_le_mul_of_nonneg_left g3 (Real.exp_pos (-(a*r n))).le
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h2
    exact h2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem valueLoss_grid_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ) :
    Integrable (fun w => Real.exp (a*t)*minLoss a (variance s t) (m+Y t w)) μ := by
  have hv := variance_pos hs ht
  apply Integrable.const_mul
  apply (integrable_const (1:ℝ)).mono'
  · exact ((minLoss_continuous (hY.shift hs ht) hv ha).measurable.comp
      (measurable_const.add (hY.measurable t))).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (minLoss_nonneg hv a _)]
    exact minLoss_le_one hv a _

/-- The value process is a submartingale of losses on every grid. -/
theorem value_submartingale (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) {δ : ℝ}
    (hδ : 0 < δ) (m : ℝ) :
    Submartingale (fun (k : ℕ) w => Real.exp (a*(k*δ))*
      minLoss a (variance s (k*δ)) (m+Y (k*δ) w))
      (⟨fun k : ℕ => F (k*δ),fun i j h => F.mono (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h) hδ.le),fun k => F.le _⟩ : Filtration ℕ m₀) μ := by
  have hk0 (k : ℕ) : 0 ≤ (k:ℝ)*δ := by positivity
  apply submartingale_of_setIntegral_le_succ
  · intro k
    apply Measurable.stronglyMeasurable
    exact ((minLoss_continuous (hY.shift hs (hk0 k)) (variance_pos hs (hk0 k)) ha).measurable.comp
      (measurable_const.add (hY.adapted _ (hk0 k)))).const_mul _
  · exact fun k => valueLoss_grid_integrable hY hs ha (hk0 k) m
  · intro k A hA
    have hv := variance_pos hs (hk0 k)
    have hv' := variance_pos hs (hk0 (k+1))
    have hcast : ((k+1:ℕ):ℝ)*δ = k*δ+δ := by push_cast; ring
    have hc := minLoss_continuous (hY.shift hs (hk0 (k+1))) hv' ha
    have h := freeze hY hs (hk0 k) (show (k:ℝ)*δ ≤ (k+1:ℕ)*δ by rw [hcast]; linarith) hc
      (fun x => by rw [abs_of_nonneg (minLoss_nonneg hv' a x)]; exact minLoss_le_one hv' a x) hA m
    have hd : ((k+1:ℕ):ℝ)*δ-k*δ = δ := by rw [hcast]; ring
    rw [hd] at h
    have hE : Real.exp (a*((k+1:ℕ)*δ)) = Real.exp (a*(k*δ))*Real.exp (a*δ) := by
      rw [← Real.exp_add,hcast,mul_add]
    rw [integral_const_mul (Real.exp (a*((k+1:ℕ)*δ))),h,hE,mul_assoc,← integral_const_mul (Real.exp (a*δ)),
      ← integral_const_mul (Real.exp (a*(k*δ)))]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun w =>
        mul_nonneg (Real.exp_pos _).le (minLoss_nonneg hv a _)
    · apply Integrable.integrableOn
      apply Integrable.const_mul
      apply Integrable.const_mul
      apply (integrable_const (1:ℝ)).mono'
      · have hcc : Continuous (fun x => ∫ z, minLoss a (variance s ((k+1:ℕ)*δ))
            (x+exposure (variance s (k*δ)) δ*z) ∂stdLaw) := by
          apply continuous_of_dominated (bound := fun _ => (1:ℝ))
          · exact fun x => (hc.comp (by fun_prop)).aestronglyMeasurable
          · refine fun x => Eventually.of_forall fun z => ?_
            rw [Real.norm_eq_abs,abs_of_nonneg (minLoss_nonneg hv' a _)]
            exact minLoss_le_one hv' a _
          · exact integrable_const _
          · exact Eventually.of_forall fun z => hc.comp (by fun_prop)
        exact (hcc.measurable.comp (measurable_const.add (hY.measurable _))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => minLoss_nonneg hv' a _)]
        calc _ ≤ ∫ _z : ℝ, (1:ℝ) ∂stdLaw := by
              apply integral_mono_of_nonneg
                (Eventually.of_forall fun _ => minLoss_nonneg hv' a _) (integrable_const _)
              exact Eventually.of_forall fun _ => minLoss_le_one hv' a _
          _ = 1 := by simp
    · refine Eventually.of_forall fun w => ?_
      have h1 := value_wait (hY.shift hs (hk0 k)) hv ha hδ (m+Y (k*δ) w)
      rw [grid_variance hs hδ.le k] at h1
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem valueLoss_tendsto (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    {τ : Ω → ℝ} {w : Ω} (h : 0 ≤ τ w) :
    Tendsto (fun n => valueLoss a s m Y (roundUp (δ n) τ) w) atTop
      (𝓝 (valueLoss a s m Y τ w)) := by
  have ht := roundUp_tendsto hδ hlim h
  have hr (n : ℕ) : 0 < roundUp (δ n) τ w-τ w := sub_pos.mpr (roundUp_bounds (hδ n) h).1
  have h1 := minLoss_right_tendsto (hY.shift hs h) (variance_pos hs h) ha (m+Y (τ w) w)
    (r := fun n => roundUp (δ n) τ w-τ w) (x := fun n => m+Y (roundUp (δ n) τ w) w) hr
    (by simpa using ht.sub_const (τ w)) ((((hY.paths w).tendsto _).comp ht).const_add m)
  have h2 (n : ℕ) : variance (variance s (τ w)) (roundUp (δ n) τ w-τ w) =
      variance s (roundUp (δ n) τ w) := by
    rw [update hs h (hr n).le,add_sub_cancel]
  simp_rw [h2] at h1
  exact ((Real.continuous_exp.tendsto _).comp (ht.const_mul a)).mul h1

theorem valueLoss_bounds (hs : 0 < s) (ha : 0 ≤ a) {τ : Ω → ℝ} {T : ℝ} {w : Ω}
    (h0 : 0 ≤ τ w) (hT : τ w ≤ T) (m : ℝ) (Y : ℝ → Ω → ℝ) :
    0 ≤ valueLoss a s m Y τ w ∧ valueLoss a s m Y τ w ≤ ruleLoss a s m Y τ w ∧
    valueLoss a s m Y τ w ≤ Real.exp (a*T) := by
  have hv := variance_pos hs h0
  have h1 : valueLoss a s m Y τ w ≤ ruleLoss a s m Y τ w :=
    mul_le_mul_of_nonneg_left (minLoss_le_ell hv a _) (Real.exp_pos _).le
  exact ⟨mul_nonneg (Real.exp_pos _).le (minLoss_nonneg hv a _),h1,
    h1.trans (ruleLoss_le hs ha h0 hT m Y)⟩

/-- Value on a grid rule as a stopped discrete process. -/
theorem grid_value_measurable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {τ : Ω → ℝ} (h : IsRule F τ) :
    Measurable (valueLoss a s m Y (roundUp δ τ)) := by
  let N := fun w => ⌊τ w/δ⌋₊+1
  have hN : Measurable N := (Nat.measurable_floor.comp (h.measurable.div_const δ)).add_const 1
  let G := fun (k : ℕ) w => Real.exp (a*(k*δ))*minLoss a (variance s (k*δ)) (m+Y (k*δ) w)
  have hG (k : ℕ) : Measurable (G k) := by
    have hk : 0 ≤ (k:ℝ)*δ := by positivity
    exact ((minLoss_continuous (hY.shift hs hk) (variance_pos hs hk) ha).measurable.comp
      (measurable_const.add (hY.measurable _))).const_mul _
  have hu : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hG
  have he : valueLoss a s m Y (roundUp δ τ) = fun w => Function.uncurry G (N w,w) := by
    funext w
    simp only [valueLoss,roundUp,Function.uncurry_apply_pair,G,N]
  rw [he]
  exact hu.comp (hN.prodMk measurable_id)

theorem valueLoss_measurable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ)
    {τ : Ω → ℝ} (h : IsRule F τ) : Measurable (valueLoss a s m Y τ) := by
  apply measurable_of_tendsto_metrizable
    (fun n : ℕ => grid_value_measurable hY hs ha m (show 0 < 1/((n:ℝ)+1) by positivity) h)
  rw [tendsto_pi_nhds]
  exact fun w => valueLoss_tendsto hY hs ha m (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (h.nonneg w)

theorem valueLoss_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    Integrable (valueLoss a s m Y τ) μ := by
  apply (integrable_const (Real.exp (a*T))).mono'
    (valueLoss_measurable hY hs ha m h).aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  have h1 := valueLoss_bounds hs ha.le (h.nonneg w) (hT w) m Y
  rw [Real.norm_eq_abs,abs_of_nonneg h1.1]
  exact h1.2.2

/-- Optional sampling for the value process at bounded ordered rules. -/
theorem value_sampling (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    {ρ τ : Ω → ℝ} {T : ℝ} (hρ : IsRule F ρ) (hτ : IsRule F τ) (hle : ∀ w, ρ w ≤ τ w)
    (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    ∫ w, valueLoss a s m Y ρ w ∂μ ≤ ∫ w, valueLoss a s m Y τ w ∂μ := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by simp only [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := by
    simp only [δ]
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv {σ : Ω → ℝ} (hσ : IsRule F σ) (hσT : ∀ w, σ w ≤ T) :
      Tendsto (fun n => ∫ w, valueLoss a s m Y (roundUp (δ n) σ) w ∂μ) atTop
        (𝓝 (∫ w, valueLoss a s m Y σ w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (a*(T+1)))
    · exact fun n => (grid_value_measurable hY hs ha m (hδ n) hσ).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun w => ?_
      have h1 := roundUp_bounds (hδ n) (hσ.nonneg w)
      have h2 := valueLoss_bounds (τ := roundUp (δ n) σ) (T := T+1) (w := w) hs ha.le
        ((hσ.nonneg w).trans h1.1.le) (by linarith [h1.2,hσT w,hδ1 n]) m Y
      rw [Real.norm_eq_abs,abs_of_nonneg h2.1]
      exact h2.2.2
    · exact Eventually.of_forall fun w => valueLoss_tendsto hY hs ha m hδ hlim (hσ.nonneg w)
  apply le_of_tendsto_of_tendsto (hconv hρ fun w => (hle w).trans (hT w)) (hconv hτ hT)
  refine Eventually.of_forall fun n => ?_
  let G : Filtration ℕ m₀ := ⟨fun k : ℕ => F (k*δ n),fun i j h => F.mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hδ n).le),fun k => F.le _⟩
  have hst {σ : Ω → ℝ} (hσ : IsRule F σ) :
      IsStoppingTime G (fun w => ((⌊σ w/δ n⌋₊+1:ℕ) : WithTop ℕ)) := by
    intro k
    have h1 := (roundUp_rule (hδ n) hσ).adapted (k*δ n)
    have he : {w | roundUp (δ n) σ w ≤ k*δ n} =
        {w | ((⌊σ w/δ n⌋₊+1:ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)} := by
      ext w
      simp only [mem_setOf_eq,roundUp]
      rw [mul_le_mul_iff_left₀ (hδ n),Nat.cast_le]
      exact WithTop.coe_le_coe.symm
    rw [he] at h1
    exact h1
  have hsub := value_submartingale hY hs ha (hδ n) m
  have h := hsub.expected_stoppedValue_mono (hst hρ) (hst hτ)
    (fun w => WithTop.coe_le_coe.mpr (Nat.succ_le_succ (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (hle w) (hδ n).le))))
    (N := ⌊T/δ n⌋₊+1) (fun w => WithTop.coe_le_coe.mpr (Nat.succ_le_succ (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (hT w) (hδ n).le))))
  exact h

/-- Before first contact the gap between stopping and value is bounded below on compact
intervals, so vanishing gaps cannot occur at quantities below t < τ. -/
theorem early_gap (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ) {w : Ω}
    {t : ℝ} (htτ : t < firstContact a s m Y w) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (h : Tendsto (fun n => Real.exp (a*r n)*ell (variance s (r n)) (m+Y (r n) w)-
      Real.exp (a*r n)*minLoss a (variance s (r n)) (m+Y (r n) w)) atTop (𝓝 0)) :
    ∃ N, ∀ n ≥ N, t < r n := by
  let G := fun u : ℝ => Real.exp (a*u)*ell (variance s u) (m+Y u w)-
      Real.exp (a*u)*minLoss a (variance s u) (m+Y u w)
  have hleast := firstContact_least hs ha m (hY.paths w)
  have key : ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ Icc (0:ℝ) t, κ ≤ G u := by
    apply isCompact_Icc.induction_on (p := fun S : Set ℝ => ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ S, κ ≤ G u)
    · exact ⟨1,one_pos,fun u hu => absurd hu (notMem_empty u)⟩
    · rintro S S' hSS ⟨κ,h1,h2⟩
      exact ⟨κ,h1,fun u hu => h2 u (hSS hu)⟩
    · rintro S S' ⟨κ,h1,h2⟩ ⟨κ',h1',h2'⟩
      refine ⟨min κ κ',lt_min h1 h1',?_⟩
      rintro u (hu | hu)
      · exact (min_le_left _ _).trans (h2 u hu)
      · exact (min_le_right _ _).trans (h2' u hu)
    · rintro u ⟨hu0,hut⟩
      have hv := variance_pos hs hu0
      have hlt : minLoss a (variance s u) (m+Y u w) < ell (variance s u) (m+Y u w) := by
        apply lt_of_le_of_ne (minLoss_le_ell hv a _)
        intro he
        exact (hut.trans_lt htτ).not_ge (hleast.2 ⟨hu0,he⟩)
      obtain ⟨δ,hδ,k,hk⟩ := minLoss_lt hlt
      let g := fun x : ℝ => ell (variance s (max x 0)) (m+Y (max x 0) w)-
        gridLoss a δ k (variance s (max x 0)) (m+Y (max x 0) w)
      have hst := state_continuous hs m (hY.paths w)
      have hgc : Continuous g := by
        have hmem (x : ℝ) : ((variance s (max x 0),m+Y (max x 0) w) : ℝ × ℝ) ∈ goodState :=
          variance_pos hs (le_max_right _ _)
        exact (ell_cont.comp_continuous hst hmem).sub
          ((gridLoss_class hδ.le a k).cont.comp_continuous hst hmem)
      have hgu : 0 < g u := by
        simp only [g,max_eq_left hu0]
        exact sub_pos.mpr hk
      refine ⟨{x | g u/2 < g x} ∩ Icc 0 t,?_,g u/2,by linarith,?_⟩
      · apply inter_mem _ self_mem_nhdsWithin
        exact mem_nhdsWithin_of_mem_nhds
          (hgc.continuousAt.eventually (Ioi_mem_nhds (by linarith : g u/2 < g u)))
      · rintro x ⟨hx,hx0,_⟩
        have hvx := variance_pos hs hx0
        have hx' : g u/2 < ell (variance s x) (m+Y x w)-
            gridLoss a δ k (variance s x) (m+Y x w) := by
          have : g u/2 < g x := hx
          simpa only [g,max_eq_left hx0] using this
        have h1 := minLoss_le_grid hvx hδ a (m+Y x w) k
        have h2 : 1 ≤ Real.exp (a*x) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hx0)
        have h3 : 0 ≤ ell (variance s x) (m+Y x w)-minLoss a (variance s x) (m+Y x w) :=
          sub_nonneg.mpr (minLoss_le_ell hvx a _)
        have h4 : G x = Real.exp (a*x)*
            (ell (variance s x) (m+Y x w)-minLoss a (variance s x) (m+Y x w)) := by
          simp only [G]
          ring
        rw [h4]
        have h5 := mul_le_mul_of_nonneg_right h2 h3
        linarith
  obtain ⟨κ,hκ,h1⟩ := key
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds hκ))
  refine ⟨N,fun n hn => ?_⟩
  by_contra! hle
  exact (h1 (r n) ⟨hr n,hle⟩).not_gt (hN n hn)

/-- First contact attains the value, so q* = inf{q : h = g} is an optimal rule. -/
theorem firstContact_optimal (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ) :
    ∫ w, ruleLoss a s m Y (firstContact a s m Y) w ∂μ = minLoss a s m := by
  let τ := firstContact a s m Y
  let Q := limitQ s a
  have hτ : IsRule F τ := firstContact_rule hY hs ha m
  have hτb := fun w => firstContact_bounds hs ha m (hY.paths w)
  have hτQ : ∀ w, τ w ≤ Q := fun w => (hτb w).2
  apply le_antisymm _ (rule_lower hY hs ha.le hτ hτQ m)
  -- near-optimal rules below Q
  have hglb := value_is_infimum hY hs ha.le m
  have hnear (n : ℕ) : ∃ σ : Ω → ℝ, IsRule F σ ∧ (∀ w, σ w ≤ Q) ∧
      ∫ w, ruleLoss a s m Y σ w ∂μ < minLoss a s m+1/((n:ℝ)+1) := by
    obtain ⟨_,⟨σ,hσ,⟨T,hT⟩,rfl⟩,_,hlt⟩ := hglb.exists_between
      (show minLoss a s m < minLoss a s m+1/((n:ℝ)+1) by
        have : 0 < 1/((n:ℝ)+1) := by positivity
        linarith)
    exact ⟨_,hσ.min (IsRule.const (limitQ_nonneg s a)),fun w => min_le_right _ _,
      (truncate_rule hY hs ha hσ hT m).trans_lt hlt⟩
  choose σ hσ hσQ hσL using hnear
  have hzero : ∫ w, valueLoss a s m Y (fun _ => 0) w ∂μ = minLoss a s m := by
    have hv0 : variance s 0 = s := by simp [variance]
    simp [valueLoss,hv0,hY.start]
  have iR (n : ℕ) := ruleLoss_integrable hY hs ha.le (hσ n) (hσQ n) m
  have iV (n : ℕ) := valueLoss_integrable hY hs ha (hσ n) (hσQ n) m
  let gap := fun (n : ℕ) (w : Ω) => ruleLoss a s m Y (σ n) w-valueLoss a s m Y (σ n) w
  have hgap0 (n : ℕ) (w : Ω) : 0 ≤ gap n w :=
    sub_nonneg.mpr (valueLoss_bounds hs ha.le ((hσ n).nonneg w) (hσQ n w) m Y).2.1
  have hgapint (n : ℕ) : ∫ w, gap n w ∂μ ≤ 1/((n:ℝ)+1) := by
    have h1 := value_sampling hY hs ha (IsRule.const le_rfl) (hσ n) (hσ n).nonneg (hσQ n) m
    rw [hzero] at h1
    rw [integral_sub (iR n) (iV n)]
    linarith [hσL n]
  have hgapt : Tendsto (fun n => ∫ w, gap n w ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (hgap0 n)) hgapint
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- a subsequence with vanishing gap almost surely
  obtain ⟨φ,hφ,hae⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => gap (φ n) w) atTop (𝓝 0) := by
    have hm (n : ℕ) : AEStronglyMeasurable (gap n) μ := ((iR n).sub (iV n)).aestronglyMeasurable
    have h1 : TendstoInMeasure μ gap atTop (fun _ => (0:ℝ)) := by
      apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hm aestronglyMeasurable_const
      have h2 (n : ℕ) : eLpNorm (gap n-fun _ => (0:ℝ)) 1 μ = ENNReal.ofReal (∫ w, gap n w ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm,
          ofReal_integral_eq_lintegral_ofReal (f := gap n) ((iR n).sub (iV n))
            (Eventually.of_forall (hgap0 n))]
        apply lintegral_congr
        intro w
        simp only [Pi.sub_apply,sub_zero]
        rw [Real.enorm_eq_ofReal (hgap0 n w)]
      simp_rw [h2]
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hgapt
    exact h1.exists_seq_tendsto_ae
  let ρ := fun (n : ℕ) (w : Ω) => min (σ (φ n) w) (τ w)
  have hρ (n : ℕ) : IsRule F (ρ n) := (hσ (φ n)).min hτ
  have hρQ (n : ℕ) (w : Ω) : ρ n w ≤ Q := (min_le_right _ _).trans (hτQ w)
  -- the earlier of the two times tends to first contact
  have hρt : ∀ᵐ w ∂μ, Tendsto (fun n => ρ n w) atTop (𝓝 (τ w)) := by
    filter_upwards [hae] with w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmain : ∃ N, ∀ n ≥ N, τ w-ε < ρ n w := by
      obtain ⟨N,hN⟩ := early_gap hY hs ha m (w := w) (t := τ w-ε) (by linarith)
        (fun n => (hσ (φ n)).nonneg w) hw
      exact ⟨N,fun n hn => lt_min (hN n hn) (by linarith)⟩
    obtain ⟨N,hN⟩ := hmain
    refine ⟨N,fun n hn => ?_⟩
    have h1 : ρ n w ≤ τ w := min_le_right _ _
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [hN n hn]
  have hbound (n : ℕ) : ∫ w, ruleLoss a s m Y (ρ n) w ∂μ ≤
      minLoss a s m+1/((φ n:ℝ)+1)+∫ w, gap (φ n) w ∂μ := by
    have h1 : ∫ w, valueLoss a s m Y (ρ n) w ∂μ ≤ minLoss a s m+1/((φ n:ℝ)+1) := by
      refine (value_sampling hY hs ha (hρ n) (hσ (φ n)) (fun w => min_le_left _ _) (hσQ _) m).trans ?_
      refine le_trans ?_ (hσL (φ n)).le
      exact integral_mono (iV _) (iR _)
        (fun w => (valueLoss_bounds hs ha.le ((hσ _).nonneg w) (hσQ _ w) m Y).2.1)
    have i1 := valueLoss_integrable hY hs ha (hρ n) (hρQ n) m
    have i2 : Integrable (gap (φ n)) μ := (iR _).sub (iV _)
    have h2 : ∫ w, ruleLoss a s m Y (ρ n) w ∂μ ≤
        ∫ w, (valueLoss a s m Y (ρ n) w+gap (φ n) w) ∂μ := by
      apply integral_mono (ruleLoss_integrable hY hs ha.le (hρ n) (hρQ n) m) (i1.add i2)
      intro w
      change ruleLoss a s m Y (ρ n) w ≤ valueLoss a s m Y (ρ n) w+gap (φ n) w
      rcases le_total (σ (φ n) w) (τ w) with hle | hle
      · have he : ρ n w = σ (φ n) w := min_eq_left hle
        simp only [gap,ruleLoss,valueLoss,he]
        linarith
      · have he : ρ n w = τ w := min_eq_right hle
        have hc := (firstContact_least hs ha m (hY.paths w)).1.2
        have hc' : minLoss a (variance s (τ w)) (m+Y (τ w) w) =
          ell (variance s (τ w)) (m+Y (τ w) w) := hc
        have h3 := hgap0 (φ n) w
        simp only [ruleLoss,valueLoss,he,hc']
        linarith
    rw [integral_add i1 i2] at h2
    linarith
  have hleft := ruleLoss_integral_tendsto hY hs ha.le m hτ hρ hρQ hρt univ
  simp only [setIntegral_univ] at hleft
  have hright : Tendsto (fun n => minLoss a s m+1/((φ n:ℝ)+1)+∫ w, gap (φ n) w ∂μ) atTop
      (𝓝 (minLoss a s m)) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h2 := (h1.const_add (minLoss a s m)).add (hgapt.comp hφ.tendsto_atTop)
    simpa using h2
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hbound)

/-- First contact is the earliest optimal bounded rule. -/
theorem firstContact_earliest (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ)
    {σ : Ω → ℝ} {T : ℝ} (hσ : IsRule F σ) (hT : ∀ w, σ w ≤ T)
    (hopt : ∫ w, ruleLoss a s m Y σ w ∂μ = minLoss a s m) :
    ∀ᵐ w ∂μ, firstContact a s m Y w ≤ σ w := by
  have iR := ruleLoss_integrable hY hs ha.le hσ hT m
  have iV := valueLoss_integrable hY hs ha hσ hT m
  have hzero : ∫ w, valueLoss a s m Y (fun _ => 0) w ∂μ = minLoss a s m := by
    have hv0 : variance s 0 = s := by simp [variance]
    simp [valueLoss,hv0,hY.start]
  have h1 := value_sampling hY hs ha (IsRule.const le_rfl) hσ hσ.nonneg hT m
  rw [hzero] at h1
  have hc := optimal_contacts iV iR
    (Eventually.of_forall fun w => (valueLoss_bounds hs ha.le (hσ.nonneg w) (hT w) m Y).2.1)
    hopt.le (le_antisymm ((integral_mono iV iR fun w =>
      (valueLoss_bounds hs ha.le (hσ.nonneg w) (hT w) m Y).2.1).trans_eq hopt) h1)
  filter_upwards [hc] with w hw
  apply (firstContact_least hs ha m (hY.paths w)).2
  refine ⟨hσ.nonneg w,?_⟩
  exact mul_left_cancel₀ (Real.exp_pos (a*σ w)).ne' hw

/-! ### Unbounded admissible rules -/

/-- The paper's admissible rules: finite stopping quantities whose truncated payoffs
are uniformly integrable. -/
structure Admissible (μ : Measure Ω) (F : Filtration ℝ m₀) (a s m : ℝ) (Y : ℝ → Ω → ℝ)
    (τ : Ω → ℝ) : Prop where
  rule : IsRule F τ
  uniform : UnifIntegrable (fun (n : ℕ) => ruleLoss a s m Y (fun w => min (τ w) n)) 1 μ
  integrable : Integrable (ruleLoss a s m Y τ) μ

/-- No admissible rule, bounded or not, improves on the value. -/
theorem admissible_lower (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) (m : ℝ)
    {τ : Ω → ℝ} (h : Admissible μ F a s m Y τ) :
    minLoss a s m ≤ ∫ w, ruleLoss a s m Y τ w ∂μ := by
  have hr (n : ℕ) : IsRule F (fun w => min (τ w) (n:ℝ)) :=
    h.rule.min (IsRule.const (Nat.cast_nonneg n))
  have hi (n : ℕ) := ruleLoss_integrable hY hs ha (hr n) (T := n) (fun w => min_le_right _ _) m
  have hpt : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => ruleLoss a s m Y (fun w => min (τ w) (n:ℝ)) w) atTop
      (𝓝 (ruleLoss a s m Y τ w)) := by
    refine Eventually.of_forall fun w => ?_
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_ge (τ w)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : min (τ w) (n:ℝ) = τ w := min_eq_left (hN.trans (by exact_mod_cast hn))
    simp only [ruleLoss,h1]
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hi n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr h.integrable) h.uniform hpt
  have hconv := tendsto_integral_of_L1' (ruleLoss a s m Y τ) h.integrable
    (Eventually.of_forall hi) hL
  exact ge_of_tendsto hconv (Eventually.of_forall fun n =>
    rule_lower hY hs ha (hr n) (fun w => min_le_right _ _) m)

/-- Every bounded rule is admissible. -/
theorem bounded_admissible (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) (m : ℝ)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) : Admissible μ F a s m Y τ := by
  have hr (n : ℕ) : IsRule F (fun w => min (τ w) (n:ℝ)) :=
    h.min (IsRule.const (Nat.cast_nonneg n))
  have hb (n : ℕ) (w : Ω) : ‖ruleLoss a s m Y (fun w => min (τ w) (n:ℝ)) w‖ ≤ Real.exp (a*T) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (ruleLoss_nonneg _ _ _ _ _ _)]
    exact ruleLoss_le (τ := fun w => min (τ w) (n:ℝ)) hs ha ((hr n).nonneg w)
      ((min_le_left _ _).trans (hT w)) m Y
  refine ⟨h,?_,ruleLoss_integrable hY hs ha h hT m⟩
  apply unifIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (ruleLoss_measurable hY (hr n).measurable a m).aestronglyMeasurable)
  intro ε hε
  refine ⟨(Real.exp (a*T)+1).toNNReal,fun n => ?_⟩
  have he : {w | (Real.exp (a*T)+1).toNNReal ≤
      ‖ruleLoss a s m Y (fun w => min (τ w) (n:ℝ)) w‖₊} = ∅ := by
    ext w
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_le]
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (by positivity),coe_nnnorm]
    linarith [hb n w]
  rw [he]
  simp

/-- The value is the attained minimum over the admissible class of the paper. -/
theorem value_attained (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ) :
    IsLeast {L | ∃ τ : Ω → ℝ, Admissible μ F a s m Y τ ∧ L = ∫ w, ruleLoss a s m Y τ w ∂μ}
      (minLoss a s m) := by
  constructor
  · exact ⟨firstContact a s m Y,bounded_admissible hY hs ha.le m (firstContact_rule hY hs ha m)
      (fun w => (firstContact_bounds hs ha m (hY.paths w)).2),(firstContact_optimal hY hs ha m).symm⟩
  · rintro _ ⟨τ,hτ,rfl⟩
    exact admissible_lower hY hs ha.le m hτ

end
end IA
