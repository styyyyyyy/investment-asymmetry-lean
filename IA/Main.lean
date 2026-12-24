import IA.Capped

/-! Static results and the signal model in the notation of the paper. Together with
`IA.Paper` this is the reader's entry point. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IA
namespace Params
variable (p : Params)

/-- Terminal wealth before the excess payoff, net of information costs. -/
def wealth (q : ℝ) : ℝ := p.R*(p.κ-p.c*q-if q = 0 then 0 else p.F)

/-- Expected utility u*(q) after the optimal investment. -/
def ustar (θ₀ q : ℝ) : ℝ := -Real.exp (-p.γ*p.wealth q)*avgLoss p.s₀ (θ₀-p.R) q

/-- Value of information v(q) = u*(q) - u*(0). -/
def v (θ₀ q : ℝ) : ℝ := p.ustar θ₀ q-p.ustar θ₀ 0

theorem v_eq (θ₀ q : ℝ) : p.v θ₀ q = infoValue p.E p.s₀ (θ₀-p.R) p.a p.b q := by
  have h0 : Real.exp (-p.γ*p.wealth 0) = p.E := by
    unfold wealth E
    congr 1
    simp
    ring
  unfold v ustar infoValue totalLoss paidLoss
  rw [h0]
  split_ifs with h
  · subst h
    rw [h0]
    ring
  · have h1 : Real.exp (-p.γ*p.wealth q) = p.E*Real.exp (p.b+p.a*q) := by
      unfold wealth E a b
      rw [if_neg h,← Real.exp_add]
      congr 1
      ring
    rw [h1]
    ring

/-- u*(q) is the optimal expected utility in the signal model, equations (1) and (3). -/
theorem ustar_optimal {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {θ₀ : ℝ} (h : SignalModel μ θ B θ₀ p.s₀) {q : ℝ} (hq : 0 ≤ q) :
    let W := fun w => holding (posteriorMean θ B θ₀ p.s₀ q w-p.R) (p.γ*variance p.s₀ q)
    Measurable[observations h q] W ∧ (∀ w, 0 ≤ W w) ∧
    policyLoss μ θ p.γ p.R (p.wealth q) W = ENNReal.ofReal (-p.ustar θ₀ q) ∧
    ∀ V : Ω → ℝ, Measurable[observations h q] V → (∀ w, 0 ≤ V w) →
      ENNReal.ofReal (-p.ustar θ₀ q) ≤ policyLoss μ θ p.γ p.R (p.wealth q) V := by
  have h1 := static_objective h p.s_pos hq p.γ_pos p.R (p.wealth q)
  have e : -p.ustar θ₀ q = Real.exp (-p.γ*p.wealth q)*avgLoss p.s₀ (θ₀-p.R) q := by
    unfold ustar
    ring
  rw [e]
  exact h1

/-- Lemma 3. -/
theorem lemma_three (θ₀ : ℝ) {q : ℝ} (hq : 0 < q) :
    p.ustar θ₀ q = -Real.exp (-p.γ*p.R*(p.κ-p.c*q-p.F))*
      (Phi (-((θ₀-p.R)*Real.sqrt (1+p.s₀*q)/(p.s₀*Real.sqrt q)))+
        1/Real.sqrt (1+p.s₀*q)*Real.exp (-((θ₀-p.R)^2)/(2*p.s₀))*
          (1-Phi (-((θ₀-p.R)/(p.s₀*Real.sqrt q))))) := by
  unfold ustar wealth
  rw [if_neg hq.ne',(static_closed_form p.s_pos (θ₀-p.R)).1 q hq,← mul_assoc]

/-- Proposition 1. -/
theorem proposition_one (θ₀ q : ℝ) :
    p.v θ₀ q = p.ustar θ₀ q+Real.exp (-p.γ*p.κ*p.R)*
      (if p.R < θ₀ then Real.exp (-((θ₀-p.R)^2)/(2*p.s₀)) else 1) := by
  have h := (static_closed_form p.s_pos (θ₀-p.R)).2.1
  have hiff : 0 < θ₀-p.R ↔ p.R < θ₀ := sub_pos
  simp only [hiff] at h
  have h0 : p.ustar θ₀ 0 = -(Real.exp (-p.γ*p.κ*p.R)*avgLoss p.s₀ (θ₀-p.R) 0) := by
    unfold ustar wealth
    rw [neg_mul]
    congr 3
    simp
    ring
  unfold v
  rw [h0,h]
  ring

/-- Proposition 1 at θ₀ = R. -/
theorem proposition_one_threshold {q : ℝ} (hq : 0 < q) :
    p.v p.R q = Real.exp (-p.γ*p.κ*p.R)-
      1/2*Real.exp (-p.γ*p.R*(p.κ-p.c*q-p.F))*(1+1/Real.sqrt (1+p.s₀*q)) := by
  rw [proposition_one,if_neg (lt_irrefl _)]
  unfold ustar wealth
  rw [if_neg hq.ne',sub_self,(static_closed_form p.s_pos 0).2.2 q hq.le,← mul_assoc]
  ring

/-- Lemma 4, in the printed form. At θ₀ = R both normal probabilities are 1/2. -/
theorem lemma_four (θ₀ : ℝ) {q : ℝ} (hq : 0 < q) :
    let A := 1+p.s₀*q
    let e := Real.exp (-((θ₀-p.R)^2)/(2*p.s₀))
    HasDerivAt (p.v θ₀) (Real.exp (p.γ*p.R*(p.c*q+p.F-p.κ))/(2*(A*Real.sqrt A))*
      (-2*p.c*p.γ*p.R*(A*Real.sqrt A)*Phi (dArg p.s₀ (θ₀-p.R) q)-
        2*p.c*p.γ*p.R*A*e*Phi (zArg p.s₀ (θ₀-p.R) q)+
        p.s₀*e*Phi (zArg p.s₀ (θ₀-p.R) q))) q := by
  intro A e
  have hA : 0 < A := by have := p.s_pos; positivity
  have hr := Real.sqrt_pos.mpr hA
  have hr2 := Real.sq_sqrt hA.le
  have hf : p.v θ₀ = infoValue p.E p.s₀ (θ₀-p.R) p.a p.b := funext (p.v_eq θ₀)
  rw [hf]
  convert infoValue_deriv p.s_pos hq p.E (θ₀-p.R) p.a p.b using 1
  rw [waitSlope,avgLoss_closed p.s_pos hq,Hpart,Jpart]
  have h1 : p.E*Real.exp p.b*Real.exp (p.a*q) = Real.exp (p.γ*p.R*(p.c*q+p.F-p.κ)) := by
    unfold E a b
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h2 : rootA p.s₀ q = Real.sqrt A := rfl
  have h3 : variance p.s₀ q = p.s₀/A := rfl
  have h4 : weight p.s₀ (θ₀-p.R) = e := rfl
  rw [h2,h3,h4,← h1]
  unfold a
  generalize Phi (dArg p.s₀ (θ₀-p.R) q) = P
  generalize Phi (zArg p.s₀ (θ₀-p.R) q) = Z
  generalize Real.sqrt A = r at hr hr2
  rw [← hr2]
  field_simp
  ring

/-- Corollary 2, printed conditions (i)-(iii). -/
theorem corollary_two_condition (θ₀ : ℝ) :
    fullInfo p.s₀ (θ₀-p.R) p.b ↔
      p.F < 1/(p.γ*p.R)*(-Real.log (Phi (-((θ₀-p.R)/Real.sqrt p.s₀)))-
        (max (θ₀-p.R) 0)^2/(2*p.s₀)) := by
  have hg : 0 < p.γ*p.R := mul_pos p.γ_pos p.R_pos
  unfold fullInfo b
  rw [one_div,← div_eq_inv_mul,lt_div_iff₀ hg,mul_comm]

/-- Choke-off marginal cost in money units. -/
def cCH (θ₀ : ℝ) : ℝ := chokeCost p.s₀ (θ₀-p.R) p.b/(p.γ*p.R)

/-- Lemma 5. -/
theorem lemma_five (θ₀ : ℝ) (h : fullInfo p.s₀ (θ₀-p.R) p.b) :
    (p.c < p.cCH θ₀ ↔ ∃ q : ℝ, 0 < q ∧ 0 < p.v θ₀ q) ∧
    (θ₀ < p.R → 0 < p.cCH θ₀ ∧ p.cCH θ₀ < p.s₀/(2*p.γ*p.R)) ∧
    (p.R < θ₀ → 0 < p.cCH θ₀ ∧ p.cCH θ₀ ≤ p.s₀/(2*p.γ*p.R)) ∧
    (θ₀ = p.R → 0 < p.cCH θ₀ ∧ p.cCH θ₀ ≤ p.s₀/(4*p.γ*p.R)) ∧
    (p.F = 0 → p.R < θ₀ → p.cCH θ₀ = p.s₀/(2*p.γ*p.R)) ∧
    (p.F = 0 → θ₀ = p.R → p.cCH θ₀ = p.s₀/(4*p.γ*p.R)) := by
  have hg : 0 < p.γ*p.R := mul_pos p.γ_pos p.R_pos
  have hγ := p.γ_pos
  have hR := p.R_pos
  obtain ⟨l1,l2,l3,l4,l5⟩ := choke_off_cost p.s_pos p.b_nonneg (θ₀-p.R) h
  have e2 : p.s₀/(2*p.γ*p.R) = p.s₀/2/(p.γ*p.R) := by field_simp
  have e4 : p.s₀/(4*p.γ*p.R) = p.s₀/4/(p.γ*p.R) := by field_simp
  have hF : p.F = 0 → p.b = 0 := fun h => by unfold b; rw [h,mul_zero]
  unfold cCH
  rw [e2,e4]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h1 := choke_iff p.E_pos p.s_pos p.b_nonneg (θ₀-p.R) p.a
    simp only [v_eq]
    rw [← h1,lt_div_iff₀ hg]
    unfold a
    rw [mul_comm]
  · intro h1
    obtain ⟨g1,g2⟩ := l1 (sub_neg.mpr h1)
    exact ⟨div_pos g1 hg,div_lt_div_of_pos_right g2 hg⟩
  · intro h1
    obtain ⟨g1,g2⟩ := l2 (sub_pos.mpr h1)
    exact ⟨div_pos g1 hg,div_le_div_of_nonneg_right g2 hg.le⟩
  · intro h1
    obtain ⟨g1,g2⟩ := l3 (sub_eq_zero.mpr h1)
    exact ⟨div_pos g1 hg,div_le_div_of_nonneg_right g2 hg.le⟩
  · intro h0 h1
    rw [l4 (hF h0) (sub_pos.mpr h1)]
  · intro h0 h1
    rw [l5 (hF h0) (sub_eq_zero.mpr h1)]

/-- Corollary 3. Wealth must be nonnegative. For κ < 0 the sign can fail, see
`negative_wealth_example`. The comparison is strict for any two risk aversions. -/
theorem corollary_three (p' : Params) (θ₀ q : ℝ) (hq : 0 < q) (hκ : 0 ≤ p.κ)
    (e1 : p'.κ = p.κ) (e2 : p'.R = p.R) (e3 : p'.c = p.c) (e4 : p'.F = p.F) (e5 : p'.s₀ = p.s₀)
    (hγ : p.γ < p'.γ) (hv : 0 < p'.v θ₀ q) : p'.v θ₀ q < p.v θ₀ q := by
  have hH := avgLoss_pos (θ₀-p.R) p.s_pos hq
  have hC : 0 < p.F+p.c*q := by
    have := p.F_nonneg
    have := mul_pos p.c_pos hq
    linarith
  have key (r : Params) (g1 : r.κ = p.κ) (g2 : r.R = p.R) (g3 : r.c = p.c) (g4 : r.F = p.F)
      (g5 : r.s₀ = p.s₀) : r.v θ₀ q = gain (r.γ*p.R*p.κ) (r.γ*p.R*(p.F+p.c*q))
        (avgLoss p.s₀ (θ₀-p.R) 0) (avgLoss p.s₀ (θ₀-p.R) q) := by
    rw [v_eq]
    unfold infoValue totalLoss paidLoss gain E a b
    rw [if_neg hq.ne',g1,g2,g3,g4,g5]
    congr 4
    ring
  rw [key p' e1 e2 e3 e4 e5] at hv ⊢
  rw [key p rfl rfl rfl rfl rfl]
  exact risk_pair p.R_pos hκ hC hH hγ hv

/-- Theorem 1. The least optimal quantity exists. -/
theorem theorem_one (θ₀ : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ (∀ t : ℝ, 0 ≤ t → p.v θ₀ t ≤ p.v θ₀ q) ∧
      (∀ t : ℝ, 0 ≤ t → p.v θ₀ q ≤ p.v θ₀ t → q ≤ t) ∧ chosen p.s₀ (θ₀-p.R) p.a p.b q := by
  obtain ⟨q,h0,h1,h2⟩ := least_static_quantity p.s_pos p.a_pos p.b_nonneg (θ₀-p.R)
  have key (t u : ℝ) : p.v θ₀ t ≤ p.v θ₀ u ↔
      totalLoss p.s₀ (θ₀-p.R) p.a p.b u ≤ totalLoss p.s₀ (θ₀-p.R) p.a p.b t := by
    rw [v_eq,v_eq]
    exact (static_properties p.s_pos).1 p.E t u p.a p.b p.E_pos
  exact ⟨q,h0,fun t ht => (key t q).mpr (h1 t ht),fun t ht h => h2 t ht ((key q t).mp h),h0,h1,h2⟩

/-- Theorem 2(iii) in c and γ. Weak monotonicity including zero, for every prior mean. -/
theorem theorem_two_monotone (p' : Params) (θ₀ : ℝ) {q q' : ℝ} (e2 : p'.R = p.R)
    (e4 : p'.F = p.F) (e5 : p'.s₀ = p.s₀) (hγ : p.γ ≤ p'.γ) (hc : p.c ≤ p'.c)
    (h : chosen p.s₀ (θ₀-p.R) p.a p.b q) (h' : chosen p'.s₀ (θ₀-p'.R) p'.a p'.b q') :
    q' ≤ q ∧ ((p.γ < p'.γ ∨ p.c < p'.c) → 0 < q' → q' < q) := by
  rw [e2,e5] at h'
  have hR := p.R_pos
  have hgR : p.γ*p.R ≤ p'.γ*p'.R := by
    rw [e2]
    exact mul_le_mul_of_nonneg_right hγ hR.le
  have hgR0 : 0 < p.γ*p.R := mul_pos p.γ_pos hR
  have ha : p.a ≤ p'.a := mul_le_mul hgR hc p.c_pos.le (hgR0.le.trans hgR)
  have hb : p.b ≤ p'.b := by
    unfold b
    rw [e4]
    exact mul_le_mul_of_nonneg_right hgR p.F_nonneg
  have hle := (static_properties p.s_pos).2.2.2 p.a p'.a p.b p'.b q q' ha hb h h'
  refine ⟨hle,fun hs hq' => ?_⟩
  have hlt : p.a < p'.a := by
    unfold a
    rcases hs with h1 | h1
    · have : p.γ*p.R < p'.γ*p'.R := by
        rw [e2]
        exact mul_lt_mul_of_pos_right h1 hR
      exact mul_lt_mul this hc p.c_pos (hgR0.le.trans hgR)
    · exact mul_lt_mul' hgR h1 p.c_pos.le (hgR0.trans_le hgR)
  exact strict_active_demand p.s_pos hlt (hq'.trans_le hle) hq' h h'

/-- The signal model generates the learning process used in the dynamic results. For each
prior mean θ₀ = R + m take any signal model with that prior. -/
def familyOfSignals (Ω : ℝ → Type) [i : ∀ m, MeasurableSpace (Ω m)] (μ : ∀ m, Measure (Ω m))
    (θ : ∀ m, Ω m → ℝ) (B : ∀ m, ℝ≥0 → Ω m → ℝ)
    (h : ∀ m, SignalModel (μ m) (θ m) (B m) (p.R+m) p.s₀) : ProcessFamily p.s₀ where
  Ω := Ω
  meas := i
  μ := μ
  F m := observations (h m)
  Y m := fun t w => posteriorMean (θ m) (B m) (p.R+m) p.s₀ t w-(p.R+m)
  prob m := model_probability (h m)
  learn m := posterior_process (h m) p.s_pos

/-- The dynamic problem is attained by the first quantity at which h = g, over all
admissible rules, starting from any amount q already acquired. -/
theorem dynamic_optimum {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ m₀} {Y : ℝ → Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hY : LearningProcess μ F (variance p.s₀ q) Y) (x : ℝ) :
    let τ := firstContact p.a (variance p.s₀ q) (x-p.R) Y
    IsRule F τ ∧ (∀ w, τ w ≤ limitQ (variance p.s₀ q) p.a) ∧
    ∫ w, p.g (x+Y (τ w) w) (q+τ w) ∂μ = p.h x q ∧
    ∀ w, 0 ≤ τ w ∧ p.h (x+Y (τ w) w) (q+τ w) = p.g (x+Y (τ w) w) (q+τ w) := by
  intro τ
  have hv := variance_pos p.s_pos hq
  have hτ := firstContact_rule hY hv p.a_pos (x-p.R)
  have hopt := firstContact_optimal hY hv p.a_pos (x-p.R)
  refine ⟨hτ,fun w => (firstContact_bounds hv p.a_pos _ (hY.paths w)).2,?_,fun w => ?_⟩
  · unfold h
    rw [← hopt,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    have hE : Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*(q+τ w)))) =
        Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q)))*Real.exp (p.a*τ w) := by
      rw [← Real.exp_add]
      congr 1
      unfold a
      ring
    have e1 : x+Y (τ w) w-p.R = x-p.R+Y (τ w) w := by ring
    have hu : variance (variance p.s₀ q) (τ w) = variance p.s₀ (q+τ w) :=
      update p.s_pos hq (hτ.nonneg w)
    change -Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*(q+τ w))))*
      ell (variance p.s₀ (q+τ w)) (x+Y (τ w) w-p.R) =
      -Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q)))*(Real.exp (p.a*τ w)*
        ell (variance (variance p.s₀ q) (τ w)) (x-p.R+Y (τ w) w))
    rw [hE,hu,e1]
    ring
  · have h1 := (firstContact_least hv p.a_pos (x-p.R) (hY.paths w)).1
    refine ⟨h1.1,?_⟩
    rw [h_eq_g,← update p.s_pos hq h1.1]
    have e1 : x+Y (τ w) w-p.R = x-p.R+Y (τ w) w := by ring
    rw [e1]
    exact h1.2

end Params
end IA
