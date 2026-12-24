import IA.Optimal

/-! The static problem from primitives, the zero-cost case of Proposition 4,
and the path comparison of Theorem OA.2. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IA

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {x s : ℝ}

/-- Expected exponential loss from investing W, with terminal wealth K before the
excess payoff W(θ - R). Expected CARA utility is its negative. -/
def policyLoss (μ : Measure Ω) (θ : Ω → ℝ) (γ R K : ℝ) (W : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (Real.exp (-γ*(K+W w*(θ w-R)))) ∂μ

theorem posterior_measurable (h : SignalModel μ θ B x s) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) :
    Measurable[observations h q] (posteriorMean θ B x s q) := by
  have h1 := ((posterior_process h hs).adapted q hq).add_const x
  simpa only [sub_add_cancel] using h1

/-- Average over the posterior error for an investment chosen from the observations. -/
theorem policyLoss_eq (h : SignalModel μ θ B x s) (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q)
    (γ R K : ℝ) {W : Ω → ℝ} (hW : Measurable[observations h q] W) :
    policyLoss μ θ γ R K W = ∫⁻ w, ENNReal.ofReal
      (Real.exp (-γ*(K+ce (posteriorMean θ B x s q w-R) (γ*variance s q) (W w)))) ∂μ := by
  have hprob := model_probability h
  have hv := variance_pos hs hq
  let X : Ω → ℝ × ℝ := fun w => (posteriorMean θ B x s q w,W w)
  let ξ : Ω → ℝ := fun w => θ w-posteriorMean θ B x s q w
  have hXF : Measurable[observations h q] X := (posterior_measurable h hs hq).prodMk hW
  have hX : Measurable X := hXF.mono ((observations h).le q) le_rfl
  have hξ : Measurable ξ := h.payoff_measurable.sub (measurable_fst.comp hX)
  obtain ⟨hl,hi⟩ := posterior_error h hs hq
  have hind : IndepFun X ξ μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hi hXF.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable).mp hind
  let G : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-γ*(K+p.1.2*(p.1.1-R+p.2))))
  have hG : Measurable G := by fun_prop
  have h1 : policyLoss μ θ γ R K W = ∫⁻ w, G (X w,ξ w) ∂μ := by
    unfold policyLoss
    apply lintegral_congr
    intro w
    simp only [G,X,ξ]
    congr 4
    ring
  have hprobξ : IsProbabilityMeasure (μ.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  have hprobX : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  rw [h1,← lintegral_map (f := G) (g := fun w => (X w,ξ w)) hG (hX.prodMk hξ),hmap,
    lintegral_prod _ hG.aemeasurable,lintegral_map hG.lintegral_prod_right' hX]
  apply lintegral_congr
  intro w
  have hl' : μ.map ξ = gaussianReal 0 (variance s q).toNNReal := hl
  rw [hl']
  simp only [G,X]
  let y := posteriorMean θ B x s q w-R
  have hint : Integrable (fun e : ℝ => Real.exp (-γ*(K+W w*(y+e))))
      (gaussianReal 0 (variance s q).toNNReal) := by
    have h2 := (integrable_exp_mul_gaussianReal (μ := 0) (v := (variance s q).toNNReal)
      (-γ*W w)).const_mul (Real.exp (-γ*(K+W w*y)))
    refine h2.congr (Eventually.of_forall fun e => ?_)
    change Real.exp (-γ*(K+W w*y))*Real.exp (-γ*W w*e) = _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun e => (Real.exp_pos _).le)]
  congr 1
  have h3 := gaussian_utility 0 (variance s q).toNNReal γ (K+W w*y) (W w)
  unfold conditionalEU at h3
  rw [integral_neg,neg_inj,Real.coe_toNNReal _ hv.le] at h3
  have h4 : (fun e : ℝ => Real.exp (-γ*(K+W w*(y+e)))) =
      fun e => Real.exp (-γ*((K+W w*y)+W w*e)) := by
    funext e
    congr 2
    ring
  rw [h4,h3]
  congr 2
  unfold ce
  ring

/-- Lemmas 2 and 3 and the static objective from primitives. Among all nonnegative
investments based on observations up to q, the smallest expected loss is
exp(-γK) H(q), attained at w* = max{(θ̂_q - R)/(γ s_q), 0}. -/
theorem static_objective (h : SignalModel μ θ B x s) (hs : 0 < s) {q γ : ℝ} (hq : 0 ≤ q)
    (hγ : 0 < γ) (R K : ℝ) :
    let W := fun w => holding (posteriorMean θ B x s q w-R) (γ*variance s q)
    Measurable[observations h q] W ∧ (∀ w, 0 ≤ W w) ∧
    policyLoss μ θ γ R K W = ENNReal.ofReal (Real.exp (-γ*K)*avgLoss s (x-R) q) ∧
    ∀ V : Ω → ℝ, Measurable[observations h q] V → (∀ w, 0 ≤ V w) →
      ENNReal.ofReal (Real.exp (-γ*K)*avgLoss s (x-R) q) ≤ policyLoss μ θ γ R K V := by
  intro W
  have hprob := model_probability h
  have hv := variance_pos hs hq
  have hp := posterior_process h hs
  have hW : Measurable[observations h q] W := by
    have h1 := ((posterior_measurable h hs hq).sub_const R).div_const (γ*variance s q)
    exact h1.max measurable_const
  have hopt (y : ℝ) : Real.exp (-γ*(K+ce y (γ*variance s q) (holding y (γ*variance s q)))) =
      Real.exp (-γ*K)*ell (variance s q) y := by
    have h1 := optimal_exponent hγ hv y
    unfold ell
    rw [← h1,← Real.exp_add]
    congr 1
    ring
  have havg : ∫ w, ell (variance s q) (posteriorMean θ B x s q w-R) ∂μ = avgLoss s (x-R) q := by
    have h1 := freeze hp hs le_rfl hq (ell_class.cont_mean hv)
      (fun y => by rw [abs_of_pos (ell_pos _ _)]; exact ell_le_one hv y)
      (A := univ) MeasurableSet.univ (x-R)
    have h0 (w : Ω) : posteriorMean θ B x s 0 w-x = 0 := hp.start w
    have hv0 : variance s 0 = s := by simp [variance]
    simp only [Measure.restrict_univ,h0,add_zero,hv0,sub_zero,integral_const,probReal_univ,one_smul] at h1
    have h2 : ∫ z, ell (variance s q) (x-R+exposure s q*z) ∂stdLaw = avgLoss s (x-R) q := by
      simp only [avgLoss,kernelLoss,ell,max_eq_left hq]
    rw [← h2,← h1]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    simp only
    congr 1
    ring
  have hval : ∫⁻ w, ENNReal.ofReal (Real.exp (-γ*K)*
      ell (variance s q) (posteriorMean θ B x s q w-R)) ∂μ =
      ENNReal.ofReal (Real.exp (-γ*K)*avgLoss s (x-R) q) := by
    have hi : Integrable (fun w => Real.exp (-γ*K)*
        ell (variance s q) (posteriorMean θ B x s q w-R)) μ := by
      have h1 := class_process_integrable ell_class hp hv q (x-R) (Real.exp (-γ*K))
      refine h1.congr (Eventually.of_forall fun w => ?_)
      simp only
      congr 2
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w =>
      (mul_pos (Real.exp_pos _) (ell_pos _ _)).le),integral_const_mul,havg]
  refine ⟨hW,fun w => le_max_right _ _,?_,?_⟩
  · rw [policyLoss_eq h hs hq γ R K hW,← hval]
    apply lintegral_congr
    intro w
    rw [← hopt]
  · intro V hV hV0
    rw [policyLoss_eq h hs hq γ R K hV,← hval]
    apply lintegral_mono
    intro w
    apply ENNReal.ofReal_le_ofReal
    rw [← hopt]
    by_cases he : V w = holding (posteriorMean θ B x s q w-R) (γ*variance s q)
    · rw [he]
    · have h1 := conditional_optimum hγ hv (hV0 w) he K
      linarith

end

/-- Lemma 3 and Proposition 1: closed form of the gross loss, including both cases
at the prior. -/
theorem static_closed_form {s : ℝ} (hs : 0 < s) (m : ℝ) :
    (∀ q : ℝ, 0 < q → avgLoss s m q =
      Phi (-(m*Real.sqrt (1+s*q)/(s*Real.sqrt q)))+
      1/Real.sqrt (1+s*q)*Real.exp (-(m^2)/(2*s))*(1-Phi (-(m/(s*Real.sqrt q))))) ∧
    avgLoss s m 0 = (if 0 < m then Real.exp (-(m^2)/(2*s)) else 1) ∧
    (∀ q : ℝ, 0 ≤ q → avgLoss s 0 q = (1+1/Real.sqrt (1+s*q))/2) := by
  refine ⟨fun q hq => ?_,?_,fun q hq => avgLoss_threshold hs hq⟩
  · rw [avgLoss_closed hs hq m,Hpart,Jpart,Phi_neg (m/(s*Real.sqrt q))]
    have h1 : dArg s m q = -(m*Real.sqrt (1+s*q)/(s*Real.sqrt q)) := by
      unfold dArg zArg rootA
      ring
    have h2 : zArg s m q = m/(s*Real.sqrt q) := by
      unfold zArg
      rw [div_div]
    rw [h1,h2]
    unfold weight rootA
    ring
  · rw [ell_avgLoss]
    split_ifs with h
    · rw [ell_high h.le,weight]
    · exact ell_low (not_lt.mp h)

/-- With no marginal cost the DM continues at every belief and every quantity. -/
theorem zero_cost_continues {v : ℝ} (hv : 0 < v) (m : ℝ) : minLoss 0 v m < ell v m := by
  refine (minLoss_le_wait hv one_pos 0 m).trans_lt ?_
  have h := avgLoss_strictAnti hv m (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) one_pos
  rw [ell_avgLoss] at h
  simpa [waitLoss] using h

/-- The equivalence in Proposition 4: some states stop and others continue below the
information limit if and only if 0 < a < s/2. -/
theorem one_sided_iff {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    (∃ β : ℝ, β < 0 ∧ ∀ m, minLoss a s m = ell s m ↔ m ≤ β) ↔ 0 < a ∧ 2*a < s := by
  constructor
  · rintro ⟨β,hβ,h⟩
    constructor
    · rcases ha.eq_or_lt with h0 | h0
      · exfalso
        rw [← h0] at h
        exact (zero_cost_continues hs β).ne ((h β).mpr le_rfl)
      · exact h0
    · by_contra! hn
      exact absurd ((h 0).mp (stop_after_horizon hs hn 0)) (not_le.mpr hβ)
  · rintro ⟨h0,h1⟩
    obtain ⟨β,hβ,h2,_⟩ := ((stopping_geometry hs h0).1 h1).2
    exact ⟨β,hβ,h2⟩

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ m₀} {s : ℝ} {Y : ℝ → Ω → ℝ}

/-- The filtration after q more units. -/
def shiftF (F : Filtration ℝ m₀) (q : ℝ) : Filtration ℝ m₀ :=
  ⟨fun t => F (q+t),fun _ _ h => F.mono (by linarith),fun t => F.le _⟩

/-- Quantities t after the current amount q₀ at which stopping is optimal along the
path w, for quadratic cost with index a. -/
def quadContactTimes (μ : Measure Ω) (F : Filtration ℝ m₀) (a s q₀ m : ℝ)
    (Y : ℝ → Ω → ℝ) (w : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ CostContact μ (shiftF F t) (fun u => u^2) a (variance s t) (q₀+t) (m+Y t w)
    (fun u w' => Y (t+u) w'-Y t w')}

/-- Theorem OA.2. The first stopping quantity exists as an infimum of a nonempty set and
falls weakly in γRc along every signal path. Wealth and the fee do not appear. -/
theorem quadratic_comparative_statics (hY : LearningProcess μ F s Y) (hs : 0 < s) {a c q₀ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hq : 0 ≤ q₀) (m : ℝ) (w : Ω) :
    (quadContactTimes μ F a s q₀ m Y w).Nonempty ∧
    sInf (quadContactTimes μ F c s q₀ m Y w) ≤ sInf (quadContactTimes μ F a s q₀ m Y w) := by
  have hshift (t : ℝ) (ht : 0 ≤ t) := hY.shift hs ht
  have hne : (quadContactTimes μ F a s q₀ m Y w).Nonempty := by
    let t := s/(4*a)
    have ht : 0 ≤ t := by positivity
    refine ⟨t,ht,?_⟩
    apply quadratic_horizon (hshift t ht) (variance_pos hs ht) ha.le (by positivity)
    have h1 := variance_le hs ht
    have h2 : 4*a*t = s := by simp only [t]; field_simp
    have h3 : 0 ≤ 4*a*q₀ := by positivity
    linarith
  refine ⟨hne,quadratic_path_order ?_ hne (fun t ht => ht.1)⟩
  rintro t ⟨ht,h⟩
  refine ⟨ht,?_⟩
  exact cost_contact_mono (hshift t ht) (variance_pos hs ht) (by fun_prop)
    (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2) ha.le hac (by positivity) _ h

end
end IA
