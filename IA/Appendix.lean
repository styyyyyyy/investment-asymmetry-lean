import IA.StaticDynamic

/-! Lemmas OA.1 and OA.2: nonnormal signal errors and a general linear signal. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IA

/-- Lemma OA.1. With n independent standardized errors, the cumulative signal and the
linear estimate converge jointly in distribution to their values in the normal model. -/
theorem iid_signal_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ : Ω → ℝ} {X : ℕ → Ω → ℝ} {θ' G : Ω' → ℝ} {x s q : ℝ}
    (hθ : Measurable θ) (hX : ∀ n, Measurable (X n)) (hθ' : Measurable θ') (hGm : Measurable G)
    (hlaw : P.map θ = P'.map θ') (hG : HasLaw G (gaussianReal 0 1) P')
    (hind' : IndepFun θ' G P')
    (h0 : P[X 0] = 0) (h1 : P[X 0 ^ 2] = 1) (hiid : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hind : ∀ n : ℕ, IndepFun θ (fun w => (Real.sqrt n)⁻¹*∑ k ∈ Finset.range n, X k w) P) :
    TendstoInDistribution
      (fun (n : ℕ) w =>
        let z := θ w*q+Real.sqrt q*((Real.sqrt n)⁻¹*∑ k ∈ Finset.range n, X k w)
        (z,variance s q*(x/s+z))) atTop
      (fun w => (θ' w*q+Real.sqrt q*G w,variance s q*(x/s+(θ' w*q+Real.sqrt q*G w))))
      (fun _ => P) P' := by
  let W := fun (n : ℕ) w => (Real.sqrt n)⁻¹*∑ k ∈ Finset.range n, X k w
  have hW (n : ℕ) : Measurable (W n) :=
    (Finset.measurable_fun_sum _ fun k _ => hX k).const_mul _
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hG h0 h1 hiid hid
  have hjoint : TendstoInDistribution (fun (n : ℕ) w => (θ w,W n w)) atTop
      (fun w => (θ' w,G w)) (fun _ => P) P' := by
    refine ⟨fun n => (hθ.prodMk (hW n)).aemeasurable,(hθ'.prodMk hGm).aemeasurable,?_⟩
    have ht := (ProbabilityMeasure.continuous_prod (α := ℝ) (β := ℝ)).tendsto
      ((⟨P'.map θ',Measure.isProbabilityMeasure_map hθ'.aemeasurable⟩ : ProbabilityMeasure ℝ),
       (⟨P'.map G,Measure.isProbabilityMeasure_map hGm.aemeasurable⟩ : ProbabilityMeasure ℝ))
    have h2 := ht.comp (tendsto_const_nhds.prodMk_nhds hclt.tendsto)
    convert h2 using 1
    · funext n
      apply Subtype.ext
      change P.map (fun w => (θ w,W n w)) = (P'.map θ').prod (P.map (W n))
      rw [← hlaw]
      exact (indepFun_iff_map_prod_eq_prod_map_map hθ.aemeasurable (hW n).aemeasurable).mp (hind n)
    · congr 1
      apply Subtype.ext
      exact (indepFun_iff_map_prod_eq_prod_map_map hθ'.aemeasurable hGm.aemeasurable).mp hind'
  exact hjoint.continuous_comp (g := fun p : ℝ × ℝ =>
    (p.1*q+Real.sqrt q*p.2,variance s q*(x/s+(p.1*q+Real.sqrt q*p.2)))) (by fun_prop)

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {x s : ℝ}

/-- Lemma 1, unconditional part. The posterior mean is normal around the prior mean. -/
theorem posterior_mean_law (h : SignalModel μ θ B x s) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) :
    μ.map (posteriorMean θ B x s q) = gaussianReal x (s^2*q/(1+s*q)).toNNReal := by
  have hp := posterior_process h hs
  have hl := hp.law 0 q le_rfl hq
  have h0 (w : Ω) : posteriorMean θ B x s 0 w-x = 0 := hp.start w
  simp only [h0,sub_zero] at hl
  have hv : variance s 0-variance s q = s^2*q/(1+s*q) := by
    rw [← variance_split hs hq]
    simp [variance]
  rw [hv] at hl
  have he : posteriorMean θ B x s q =
      (fun y => y+x) ∘ (fun w => posteriorMean θ B x s q w-x) := by
    funext w
    simp
  rw [he,← Measure.map_map (by fun_prop) (hp.measurable q),hl,gaussianReal_map_add_const,zero_add]

/-- Lemma 1 as printed, with both standard normal variables and their independence. -/
theorem lemma_one (h : SignalModel μ θ B x s) (hs : 0 < s) {q : ℝ} (hq : 0 < q) :
    ∃ εq ε : Ω → ℝ, Measurable[observations h q] εq ∧
      μ.map εq = gaussianReal 0 1 ∧ μ.map ε = gaussianReal 0 1 ∧
      Indep (observations h q) (MeasurableSpace.comap ε inferInstance) μ ∧ IndepFun εq ε μ ∧
      (∀ w, θ w = x+Real.sqrt (s^2*q/(1+s*q))*εq w+Real.sqrt (variance s q)*ε w) ∧
      (∀ w, θ w = posteriorMean θ B x s q w+Real.sqrt (variance s q)*ε w) ∧
      (∀ w, posteriorMean θ B x s q w = x+Real.sqrt (s^2*q/(1+s*q))*εq w) := by
  have hp := posterior_process h hs
  have hv := variance_pos hs hq.le
  have hd : 0 < s^2*q/(1+s*q) := by positivity
  have hrv := Real.sqrt_pos.mpr hv
  have hrd := Real.sqrt_pos.mpr hd
  let εq := fun w => (posteriorMean θ B x s q w-x)/Real.sqrt (s^2*q/(1+s*q))
  let ε := fun w => (θ w-posteriorMean θ B x s q w)/Real.sqrt (variance s q)
  obtain ⟨hl,hi⟩ := posterior_error h hs hq.le
  have hmε : Measurable (fun w => θ w-posteriorMean θ B x s q w) := by
    have h1 := (hp.measurable q).add_const x
    simp only [sub_add_cancel] at h1
    exact h.payoff_measurable.sub h1
  have hεqF : Measurable[observations h q] εq := (hp.adapted q hq.le).div_const _
  have hscale {v : ℝ} (hv : 0 < v) :
      (gaussianReal 0 v.toNNReal).map (fun y => y/Real.sqrt v) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const,zero_div]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_div,NNReal.coe_mk,Real.coe_toNNReal _ hv.le,Real.sq_sqrt hv.le,
      NNReal.coe_one]
    exact div_self hv.ne'
  have hindε : Indep (observations h q) (MeasurableSpace.comap ε inferInstance) μ := by
    apply indep_of_indep_of_le_right hi
    rintro _ ⟨S,hS,rfl⟩
    exact ⟨(fun y => y/Real.sqrt (variance s q)) ⁻¹' S,
      (by fun_prop : Measurable fun y : ℝ => y/Real.sqrt (variance s q)) hS,rfl⟩
  refine ⟨εq,ε,hεqF,?_,?_,hindε,?_,?_,?_,?_⟩
  · have hl2 := hp.law 0 q le_rfl hq.le
    have h0 (w : Ω) : posteriorMean θ B x s 0 w-x = 0 := hp.start w
    simp only [h0,sub_zero] at hl2
    have hvv : variance s 0-variance s q = s^2*q/(1+s*q) := by
      rw [← variance_split hs hq.le]
      simp [variance]
    rw [hvv] at hl2
    have he : εq = (fun y => y/Real.sqrt (s^2*q/(1+s*q))) ∘
        (fun w => posteriorMean θ B x s q w-x) := rfl
    rw [he,← Measure.map_map (by fun_prop) (hp.measurable q),hl2,hscale hd]
  · have he : ε = (fun y => y/Real.sqrt (variance s q)) ∘
        (fun w => θ w-posteriorMean θ B x s q w) := rfl
    rw [he,← Measure.map_map (by fun_prop) hmε,hl,hscale hv]
  · rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindε hεqF.comap_le
  · intro w
    simp only [εq,ε]
    rw [mul_div_cancel₀ _ hrd.ne',mul_div_cancel₀ _ hrv.ne']
    ring
  · intro w
    simp only [ε]
    rw [mul_div_cancel₀ _ hrv.ne']
    ring
  · intro w
    simp only [εq]
    rw [mul_div_cancel₀ _ hrd.ne']
    ring

/-- Lemma OA.2. The centered signal bθp + σB_p carries the information of a unit signal
with q = b²p/σ², whose noise is again standard normal with variance q. -/
theorem predictive_signal {p b σ : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hσ : 0 < σ) (t n : ℝ) :
    let q := b^2*p/σ^2
    (b/σ^2)*(b*t*p+σ*n) = t*q+(b/σ)*n ∧
    variance s q = σ^2*s/(σ^2+b^2*s*p) ∧
    s-variance s q = b^2*s^2*p/(σ^2+b^2*s*p) ∧
    variance s q*(x/s+(t*q+(b/σ)*n)) = (σ^2*x+b^2*s*p*t+b*σ*s*n)/(σ^2+b^2*s*p) := by
  intro q
  have h1 : variance s q = σ^2*s/(σ^2+b^2*s*p) := predictive hs hp hσ
  have h2 : 0 < σ^2+b^2*s*p := by positivity
  refine ⟨by simp only [q]; field_simp,h1,?_,?_⟩
  · rw [h1]
    field_simp
    ring
  · rw [h1]
    simp only [q]
    field_simp
    ring

end

/-- Law of the rescaled noise in Lemma OA.2: (b/σ)B_p has variance b²p/σ². -/
theorem predictive_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (h : IsBrownian μ B) (b σ : ℝ) (u t : ℝ≥0) :
    cov[fun w => (b/σ)*B u w,fun w => (b/σ)*B t w; μ] = (b^2/σ^2)*min u t := by
  rw [covariance_const_mul_left,covariance_const_mul_right,h.cov]
  ring

end IA
