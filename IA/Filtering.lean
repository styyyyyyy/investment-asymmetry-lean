import IA.Process

/-! Lemma 1. The payoff θ is normal and the signal is Z_q = θq + B_q. The
posterior mean s_q(x/s + Z_q) has independent Gaussian increments with clock
s - s_q in the observation filtration, and the error θ - θ̂_q is independent of the
observations with variance s_q. Nothing about the filter is assumed. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IA

/-- Standard Brownian motion: continuous centered Gaussian process with covariance min. -/
structure IsBrownian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (B t)
  start : ∀ w, B 0 w = 0
  paths : ∀ w, Continuous (fun t => B t w)
  gaussian : IsGaussianProcess B μ
  mean : ∀ t, ∫ w, B t w ∂μ = 0
  cov : ∀ u t, cov[B u, B t; μ] = min u t

/-- The model of Section 3: a normal payoff and an independent noise process. -/
structure SignalModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ : Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (x s : ℝ) : Prop where
  payoff_measurable : Measurable θ
  prior : μ.map θ = gaussianReal x s.toNNReal
  noise : IsBrownian μ B
  indep : IndepFun θ (fun w t => B t w) μ

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {x s : ℝ}

def signal (θ : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ := θ w*t+B t w

def posteriorMean (θ : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (x s : ℝ) (t : ℝ) (w : Ω) : ℝ :=
  variance s (max t 0)*(x/s+signal θ B t.toNNReal w)

/-- Payoff and noise as one family. -/
def joint (θ : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) : Option ℝ≥0 → Ω → ℝ
  | none => θ
  | some t => B t

theorem joint_gaussian (h : SignalModel μ θ B x s) : IsGaussianProcess (joint θ B) μ where
  hasGaussianLaw I := by
    classical
    let J := I.eraseNone
    have h1 : HasGaussianLaw θ μ := ⟨by rw [h.prior]; infer_instance⟩
    have h2 := h.noise.gaussian.hasGaussianLaw J
    have h3 : IndepFun θ (fun w => J.restrict (B · w)) μ :=
      h.indep.comp (φ := id) (ψ := fun f : ℝ≥0 → ℝ => J.restrict f) measurable_id
        (Finset.measurable_restrict J)
    have h4 := h3.hasGaussianLaw h1 h2
    let K : (ℝ × (J → ℝ)) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun p i => match i with
          | ⟨none,_⟩ => p.1
          | ⟨some t,ht⟩ => p.2 ⟨t,Finset.mem_eraseNone.mpr ht⟩
        map_add' := by
          intro p q
          funext i
          rcases i with ⟨_|t,ht⟩ <;> rfl
        map_smul' := by
          intro c p
          funext i
          rcases i with ⟨_|t,ht⟩ <;> rfl }
    have h5 := h4.map K.toContinuousLinearMap
    convert h5 using 1
    funext w i
    rcases i with ⟨_|t,ht⟩ <;> rfl

theorem model_probability (h : SignalModel μ θ B x s) : IsProbabilityMeasure μ :=
  h.noise.gaussian.isProbabilityMeasure

theorem signal_measurable (h : SignalModel μ θ B x s) (t : ℝ≥0) : Measurable (signal θ B t) :=
  (h.payoff_measurable.mul_const _).add (h.noise.measurable t)

theorem payoff_law (h : SignalModel μ θ B x s) : HasLaw θ (gaussianReal x s.toNNReal) μ :=
  ⟨h.payoff_measurable.aemeasurable,h.prior⟩

theorem payoff_lp (h : SignalModel μ θ B x s) : MemLp θ 2 μ :=
  (joint_gaussian h).hasGaussianLaw_eval none |>.memLp_two

theorem noise_lp (h : SignalModel μ θ B x s) (t : ℝ≥0) : MemLp (B t) 2 μ :=
  (h.noise.gaussian.hasGaussianLaw_eval t).memLp_two

theorem signal_lp (h : SignalModel μ θ B x s) (t : ℝ≥0) : MemLp (signal θ B t) 2 μ :=
  ((payoff_lp h).mul_const _).add (noise_lp h t)

theorem payoff_mean (h : SignalModel μ θ B x s) : ∫ w, θ w ∂μ = x := by
  have h1 := integral_map (μ := μ) h.payoff_measurable.aemeasurable
    (f := fun y : ℝ => y) (by fun_prop)
  rw [h.prior,integral_id_gaussianReal] at h1
  exact h1.symm

theorem payoff_cov (h : SignalModel μ θ B x s) (hs : 0 < s) : cov[θ, θ; μ] = s := by
  rw [covariance_self h.payoff_measurable.aemeasurable]
  have h1 := variance_map (μ := μ) (Y := θ) (X := fun y : ℝ => y) (by fun_prop)
    h.payoff_measurable.aemeasurable
  rw [h.prior,variance_fun_id_gaussianReal,Real.coe_toNNReal _ hs.le] at h1
  exact h1.symm

theorem payoff_noise_cov (h : SignalModel μ θ B x s) (t : ℝ≥0) : cov[θ, B t; μ] = 0 := by
  have h1 : IndepFun θ (B t) μ := h.indep.comp measurable_id (measurable_pi_apply t)
  exact h1.covariance_eq_zero (payoff_lp h) (noise_lp h t)

theorem payoff_signal_cov (h : SignalModel μ θ B x s) (hs : 0 < s) (t : ℝ≥0) :
    cov[θ, signal θ B t; μ] = s*t := by
  have := model_probability h
  have h1 : signal θ B t = (fun w => θ w*(t:ℝ))+B t := rfl
  rw [h1,covariance_add_right (payoff_lp h) ((payoff_lp h).mul_const _) (noise_lp h t),
    covariance_mul_const_right,payoff_cov h hs,payoff_noise_cov h,add_zero]

theorem signal_cov (h : SignalModel μ θ B x s) (hs : 0 < s) (u t : ℝ≥0) :
    cov[signal θ B u, signal θ B t; μ] = s*u*t+min u t := by
  have := model_probability h
  have h1 : signal θ B u = (fun w => θ w*(u:ℝ))+B u := rfl
  rw [h1,covariance_add_left ((payoff_lp h).mul_const _) (noise_lp h u) (signal_lp h t),
    covariance_mul_const_left,payoff_signal_cov h hs]
  have h2 : signal θ B t = (fun w => θ w*(t:ℝ))+B t := rfl
  rw [h2,covariance_add_right (noise_lp h u) ((payoff_lp h).mul_const _) (noise_lp h t),
    covariance_mul_const_right,covariance_comm,payoff_noise_cov h,h.noise.cov]
  ring

theorem signal_mean (h : SignalModel μ θ B x s) (t : ℝ≥0) :
    ∫ w, signal θ B t w ∂μ = x*t := by
  have := model_probability h
  unfold signal
  rw [integral_add (((payoff_lp h).integrable one_le_two).mul_const _)
    ((noise_lp h t).integrable one_le_two),integral_mul_const,payoff_mean h,h.noise.mean,add_zero]

/-- A residual α·θ + β·Z_t + γ·Z_u. -/
def residual (θ : Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (α β γ : ℝ) (t u : ℝ≥0) (w : Ω) : ℝ :=
  α*θ w+β*signal θ B t w+γ*signal θ B u w

theorem past_residual_gaussian (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u q : ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun (v : {v : ℝ≥0 // v ≤ q}) => signal θ B v)
      (fun (_ : Unit) => residual θ B α β γ t u)) μ := by
  classical
  apply (joint_gaussian h).of_isGaussianProcess
  rintro (v | _)
  · refine ⟨{none,some v.1},LinearMap.toContinuousLinearMap
      { toFun := fun p => p ⟨none,by simp⟩*(v.1:ℝ)+p ⟨some v.1,by simp⟩
        map_add' := by intro p q; simp only [Pi.add_apply]; ring
        map_smul' := by intro c p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },fun w => rfl⟩
  · refine ⟨{none,some t,some u},LinearMap.toContinuousLinearMap
      { toFun := fun p => α*p ⟨none,by simp⟩+
          β*(p ⟨none,by simp⟩*(t:ℝ)+p ⟨some t,by simp⟩)+
          γ*(p ⟨none,by simp⟩*(u:ℝ)+p ⟨some u,by simp⟩)
        map_add' := by intro p q; simp only [Pi.add_apply]; ring
        map_smul' := by intro c p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },fun w => rfl⟩

theorem residual_lp (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u : ℝ≥0) :
    MemLp (residual θ B α β γ t u) 2 μ :=
  (((payoff_lp h).const_mul α).add ((signal_lp h t).const_mul β)).add ((signal_lp h u).const_mul γ)

theorem residual_measurable (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u : ℝ≥0) :
    Measurable (residual θ B α β γ t u) :=
  ((h.payoff_measurable.const_mul α).add ((signal_measurable h t).const_mul β)).add
    ((signal_measurable h u).const_mul γ)

theorem residual_cov (h : SignalModel μ θ B x s) {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (α β γ : ℝ) (t u : ℝ≥0) :
    cov[X, residual θ B α β γ t u; μ] =
      α*cov[X, θ; μ]+β*cov[X, signal θ B t; μ]+γ*cov[X, signal θ B u; μ] := by
  have := model_probability h
  have h1 : residual θ B α β γ t u =
      ((fun w => α*θ w)+(fun w => β*signal θ B t w))+(fun w => γ*signal θ B u w) := rfl
  have l1 := (payoff_lp h).const_mul α
  have l2 := (signal_lp h t).const_mul β
  have l3 := (signal_lp h u).const_mul γ
  rw [h1,covariance_add_right hX (l1.add l2) l3,covariance_add_right hX l1 l2,
    covariance_const_mul_right,covariance_const_mul_right,covariance_const_mul_right]

theorem residual_mean (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u : ℝ≥0) :
    ∫ w, residual θ B α β γ t u w ∂μ = α*x+β*(x*t)+γ*(x*u) := by
  have := model_probability h
  have l1 := ((payoff_lp h).const_mul α).integrable one_le_two
  have l2 := ((signal_lp h t).const_mul β).integrable one_le_two
  have l3 := ((signal_lp h u).const_mul γ).integrable one_le_two
  have l12 : Integrable (fun w => α*θ w+β*signal θ B t w) μ := l1.add l2
  unfold residual
  rw [integral_add l12 l3,integral_add l1 l2,integral_const_mul,integral_const_mul,
    integral_const_mul,payoff_mean h,signal_mean h,signal_mean h]

/-- Observation filtration, indexed by real time and constant before zero. -/
def observations (h : SignalModel μ θ B x s) : Filtration ℝ m₀ :=
  Filtration.natural (fun t : ℝ => signal θ B t.toNNReal)
    (fun t => (signal_measurable h t.toNNReal).stronglyMeasurable)

/-- A residual uncorrelated with every past signal is independent of the past. -/
theorem residual_independent (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u q : ℝ≥0)
    (hz : ∀ v : ℝ≥0, v ≤ q → cov[signal θ B v, residual θ B α β γ t u; μ] = 0) :
    Indep (observations h (q:ℝ))
      (MeasurableSpace.comap (residual θ B α β γ t u) inferInstance) μ := by
  have h1 := (past_residual_gaussian h α β γ t u q).indepFun_of_covariance_eq_zero
    (fun v => (signal_measurable h v.1).aemeasurable)
    (fun _ => (residual_measurable h α β γ t u).aemeasurable) (fun v _ => hz v.1 v.2)
  have h2 := h1.comp measurable_id (measurable_pi_apply (default : Unit))
  rw [IndepFun_iff_Indep] at h2
  apply indep_of_indep_of_le_left h2
  change (⨆ j ≤ (q:ℝ), MeasurableSpace.comap (signal θ B j.toNNReal) inferInstance) ≤ _
  apply iSup₂_le
  intro j hj
  have hjq : j.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.mpr hj
  rintro _ ⟨S,hS,rfl⟩
  exact ⟨(fun f : {v : ℝ≥0 // v ≤ q} → ℝ => f ⟨j.toNNReal,hjq⟩) ⁻¹' S,
    measurable_pi_apply _ hS,rfl⟩

theorem residual_law (h : SignalModel μ θ B x s) (α β γ : ℝ) (t u : ℝ≥0) {m v : ℝ}
    (hm : α*x+β*(x*t)+γ*(x*u) = m) (hv : cov[residual θ B α β γ t u,
      residual θ B α β γ t u; μ] = v) :
    μ.map (residual θ B α β γ t u) = gaussianReal m v.toNNReal := by
  have hg : HasGaussianLaw (residual θ B α β γ t u) μ :=
    (past_residual_gaussian h α β γ t u 0).hasGaussianLaw_eval (Sum.inr ())
  have hmeas := (residual_measurable h α β γ t u).aemeasurable (μ := μ)
  rw [IsGaussian.eq_gaussianReal _ hg.isGaussian_map]
  rw [integral_map hmeas (by fun_prop),variance_id_map hmeas]
  rw [covariance_self hmeas] at hv
  rw [hv]
  congr 1
  rw [← hm]
  exact residual_mean h α β γ t u

theorem variance_identity (hs : 0 < s) (t : ℝ≥0) : variance s t*(1+s*t) = s := by
  unfold variance
  have : 0 < 1+s*(t:ℝ) := by positivity
  field_simp

/-- Independent Gaussian increments of the posterior mean. -/
theorem posterior_process (h : SignalModel μ θ B x s) (hs : 0 < s) :
    LearningProcess μ (observations h) s (fun t w => posteriorMean θ B x s t w-x) := by
  have hprob := model_probability h
  have hmeas (t : ℝ) : Measurable (posteriorMean θ B x s t) :=
    ((signal_measurable h _).const_add _).const_mul _
  have hinc (u t : ℝ) (hu : 0 ≤ u) (ht : u ≤ t) :
      (fun w => (posteriorMean θ B x s t w-x)-(posteriorMean θ B x s u w-x)) =
      fun w => residual θ B 0 (variance s t) (-variance s u) t.toNNReal u.toNNReal w+
        (variance s t-variance s u)*(x/s) := by
    funext w
    simp only [posteriorMean,residual,max_eq_left hu,max_eq_left (hu.trans ht)]
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t _
    have h1 : Measurable[observations h t] (signal θ B t.toNNReal) := by
      have h2 := Filtration.stronglyAdapted_natural (u := fun t : ℝ => signal θ B t.toNNReal)
        (fun t => (signal_measurable h t.toNNReal).stronglyMeasurable)
      exact (h2 t).measurable
    exact ((h1.const_add _).const_mul _).sub_const _
  · exact fun t => (hmeas t).sub_const _
  · intro w
    simp only [posteriorMean,signal,max_self,Real.toNNReal_zero,NNReal.coe_zero,mul_zero,
      h.noise.start,add_zero,variance]
    field_simp
    ring
  · intro w
    have h1 : Continuous (fun t : ℝ => variance s (max t 0)) := by
      unfold variance
      apply continuous_const.div (by fun_prop)
      intro t
      have := le_max_right t (0:ℝ)
      positivity
    have h2 : Continuous (fun t : ℝ => signal θ B t.toNNReal w) := by
      unfold signal
      exact (continuous_const.mul (NNReal.continuous_coe.comp continuous_real_toNNReal)).add
        ((h.noise.paths w).comp continuous_real_toNNReal)
    exact (h1.mul (continuous_const.add h2)).sub continuous_const
  · intro u t hu ht
    have ht0 := hu.trans ht
    lift u to ℝ≥0 using hu
    lift t to ℝ≥0 using ht0
    have hut : u ≤ t := by exact_mod_cast ht
    have hiu := variance_identity hs u
    have hit := variance_identity hs t
    have hl := residual_law h 0 (variance s t) (-variance s u) t u
      (m := (variance s u-variance s t)*(x/s)) (v := variance s u-variance s t) ?_ ?_
    · have h1 := hinc (u:ℝ) (t:ℝ) u.2 ht
      simp only [Real.toNNReal_coe] at h1
      rw [h1]
      have h2 : (fun w => residual θ B 0 (variance s t) (-variance s u) t u w+
          (variance s t-variance s u)*(x/s)) =
          (fun y => y+(variance s t-variance s u)*(x/s)) ∘
            residual θ B 0 (variance s t) (-variance s u) t u := rfl
      rw [h2,← Measure.map_map (by fun_prop) (residual_measurable h _ _ _ _ _),hl,
        gaussianReal_map_add_const]
      congr 1
      ring
    · have e1 : variance s t*(t:ℝ) = 1-variance s t/s := by field_simp; linarith
      have e2 : variance s u*(u:ℝ) = 1-variance s u/s := by field_simp; linarith
      calc _ = x*(variance s t*(t:ℝ))-x*(variance s u*(u:ℝ)) := by ring
        _ = _ := by rw [e1,e2]; ring
    · rw [residual_cov h (residual_lp h _ _ _ _ _),covariance_comm (Y := signal θ B t),
        covariance_comm (Y := signal θ B u),residual_cov h (signal_lp h t),
        residual_cov h (signal_lp h u),signal_cov h hs,signal_cov h hs,signal_cov h hs,
        signal_cov h hs,min_self,min_self,min_eq_right hut,min_eq_left hut]
      have e1 : variance s t*(s*t*t+t) = s*t := by linear_combination (t:ℝ)*hit
      have e2 : variance s u*(s*u*u+u) = s*u := by linear_combination (u:ℝ)*hiu
      have e3 : variance s t*(s*t*u+u) = s*u := by linear_combination (u:ℝ)*hit
      have e4 : variance s t*(s*t) = s-variance s t := by linear_combination hit
      have e5 : variance s u*(s*u) = s-variance s u := by linear_combination hiu
      have e6 : (s*u*t+u:ℝ) = s*t*u+u := by ring
      rw [e6]
      linear_combination variance s t*e1-variance s u*e3-variance s u*e3+variance s u*e2+
        e4-e5
  · intro u t hu ht
    have ht0 := hu.trans ht
    lift u to ℝ≥0 using hu
    lift t to ℝ≥0 using ht0
    have hut : u ≤ t := by exact_mod_cast ht
    have hiu := variance_identity hs u
    have hit := variance_identity hs t
    have h1 := residual_independent h 0 (variance s t) (-variance s u) t u u ?_
    · apply indep_of_indep_of_le_right h1
      rw [hinc (u:ℝ) (t:ℝ) u.2 ht]
      simp only [Real.toNNReal_coe]
      rintro _ ⟨S,hS,rfl⟩
      exact ⟨(fun y => y+(variance s t-variance s u)*(x/s)) ⁻¹' S,
        (by fun_prop : Measurable fun y : ℝ => y+(variance s t-variance s u)*(x/s)) hS,rfl⟩
    · intro v hv
      rw [residual_cov h (signal_lp h v),signal_cov h hs,signal_cov h hs,
        min_eq_left hv,min_eq_left (hv.trans hut)]
      linear_combination (v:ℝ)*hit-(v:ℝ)*hiu

/-- Lemma 1, conditional part: the posterior error is N(0,s_q) and independent of
the observations up to q. -/
theorem posterior_error (h : SignalModel μ θ B x s) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) :
    μ.map (fun w => θ w-posteriorMean θ B x s q w) = gaussianReal 0 (variance s q).toNNReal ∧
    Indep (observations h q) (MeasurableSpace.comap
      (fun w => θ w-posteriorMean θ B x s q w) inferInstance) μ := by
  have hprob := model_probability h
  lift q to ℝ≥0 using hq
  have hiq := variance_identity hs q
  have he : (fun w => θ w-posteriorMean θ B x s q w) =
      fun w => residual θ B 1 (-variance s q) 0 q q w+(-(variance s q*(x/s))) := by
    funext w
    simp only [posteriorMean,residual,Real.toNNReal_coe,max_eq_left (NNReal.coe_nonneg q)]
    ring
  constructor
  · have hl := residual_law h 1 (-variance s q) 0 q q
      (m := variance s q*(x/s)) (v := variance s q) ?_ ?_
    · rw [he]
      have h2 : (fun w => residual θ B 1 (-variance s q) 0 q q w+(-(variance s q*(x/s)))) =
          (fun y => y+(-(variance s q*(x/s)))) ∘ residual θ B 1 (-variance s q) 0 q q := rfl
      rw [h2,← Measure.map_map (by fun_prop) (residual_measurable h _ _ _ _ _),hl,
        gaussianReal_map_add_const]
      congr 1
      ring
    · have e1 : variance s q*(q:ℝ) = 1-variance s q/s := by field_simp; linarith
      calc _ = x-x*(variance s q*(q:ℝ)) := by ring
        _ = _ := by rw [e1]; ring
    · rw [residual_cov h (residual_lp h _ _ _ _ _),covariance_comm (Y := θ),
        covariance_comm (Y := signal θ B q),residual_cov h (payoff_lp h),
        residual_cov h (signal_lp h q),payoff_cov h hs,payoff_signal_cov h hs,
        covariance_comm (X := signal θ B q) (Y := θ),payoff_signal_cov h hs,signal_cov h hs,min_self]
      linear_combination (variance s q*(q:ℝ)-1)*hiq
  · have h1 := residual_independent h 1 (-variance s q) 0 q q q ?_
    · apply indep_of_indep_of_le_right h1
      rw [he]
      rintro _ ⟨S,hS,rfl⟩
      exact ⟨(fun y => y+(-(variance s q*(x/s)))) ⁻¹' S,
        (by fun_prop : Measurable fun y : ℝ => y+(-(variance s q*(x/s)))) hS,rfl⟩
    · intro v hv
      rw [residual_cov h (signal_lp h v),covariance_comm (Y := θ),payoff_signal_cov h hs,
        signal_cov h hs,min_eq_left hv]
      linear_combination -(v:ℝ)*hiq

end
end IA
