import IA.Quadratic
import IA.Appendix

/-! The numbered results in the notation of the paper.
κ wealth, γ risk aversion, R gross return, c and F costs, θ₀ prior mean, s₀ prior
variance. Internally a = γRc, b = γRF, m = θ₀ - R. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IA

/-- Primitive parameters and their maintained signs. -/
structure Params where
  κ : ℝ
  γ : ℝ
  R : ℝ
  c : ℝ
  F : ℝ
  s₀ : ℝ
  γ_pos : 0 < γ
  R_gt : 1 < R
  c_pos : 0 < c
  F_nonneg : 0 ≤ F
  s_pos : 0 < s₀

namespace Params
variable (p : Params)
theorem R_pos : 0 < p.R := one_pos.trans p.R_gt
def a : ℝ := p.γ*p.R*p.c
def b : ℝ := p.γ*p.R*p.F
def E : ℝ := Real.exp (-(p.γ*p.R*p.κ))
theorem a_pos : 0 < p.a := mul_pos (mul_pos p.γ_pos p.R_pos) p.c_pos
theorem b_nonneg : 0 ≤ p.b := mul_nonneg (mul_pos p.γ_pos p.R_pos).le p.F_nonneg
theorem E_pos : 0 < p.E := Real.exp_pos _

/-- c < s₀/(2γR) in the paper is 2a < s₀. -/
theorem active_iff : p.c < p.s₀/(2*p.γ*p.R) ↔ 2*p.a < p.s₀ := by
  have h : 0 < 2*p.γ*p.R := mul_pos (mul_pos two_pos p.γ_pos) p.R_pos
  rw [lt_div_iff₀ h]
  unfold a
  constructor <;> intro h <;> linarith

/-- The information limit q̄. -/
def qbar : ℝ := limitQ p.s₀ p.a

theorem qbar_eq : p.qbar = max (1/(2*p.γ*p.R*p.c)-1/p.s₀) 0 := by
  have h : 2*(p.γ*p.R*p.c) = 2*p.γ*p.R*p.c := by ring
  unfold qbar limitQ horizon a
  rw [h]

theorem qbar_formula (h : p.c < p.s₀/(2*p.γ*p.R)) :
    p.qbar = (p.s₀-2*p.c*p.γ*p.R)/(2*p.s₀*p.c*p.γ*p.R) := by
  have h1 := (limitQ_active p.s_pos p.a_pos (p.active_iff.mp h)).2.1
  have hγ := p.γ_pos; have hR := p.R_pos; have hc := p.c_pos; have hs := p.s_pos
  unfold qbar
  rw [h1]
  unfold a
  field_simp

/-- F∞ from Corollary 5. -/
def Finf : ℝ := Real.log (1+p.s₀*p.qbar)/(2*p.γ*p.R)-p.c*p.qbar

theorem fee_iff : p.F < p.Finf ↔ p.b < entryValue p.s₀ p.a := by
  have hg : 0 < p.γ*p.R := mul_pos p.γ_pos p.R_pos
  have he : p.γ*p.R*p.Finf = entryValue p.s₀ p.a := by
    have hγ := p.γ_pos; have hR := p.R_pos
    unfold Finf entryValue qbar
    rw [mul_sub]
    congr 1
    · field_simp
    · unfold a; ring
  rw [← he]
  unfold b
  exact (mul_lt_mul_iff_right₀ hg).symm

/-- Exercise utility g(x,q) after entry, equation (6). -/
def g (x q : ℝ) : ℝ :=
  -Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q)))*ell (variance p.s₀ q) (x-p.R)

theorem g_cases (x q : ℝ) : p.g x q =
    if p.R ≤ x then -Real.exp (-((x-p.R)^2/(2*variance p.s₀ q))-p.γ*p.R*(p.κ-p.F-p.c*q))
    else -Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q))) := by
  unfold g ell
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h),neg_mul,← Real.exp_add]
    congr 2
    ring
  · rw [max_eq_right (by linarith)]
    simp

/-- Continuation value h(x,q) after entry. -/
def h (x q : ℝ) : ℝ :=
  -Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q)))*minLoss p.a (variance p.s₀ q) (x-p.R)

theorem h_eq_g (x q : ℝ) : p.h x q = p.g x q ↔ Contact p.a (variance p.s₀ q) (x-p.R) := by
  unfold h g Contact
  rw [neg_mul,neg_mul,neg_inj,mul_right_inj' (Real.exp_pos _).ne']

theorem h_gt_g (x q : ℝ) : p.g x q < p.h x q ↔
    minLoss p.a (variance p.s₀ q) (x-p.R) < ell (variance p.s₀ q) (x-p.R) := by
  unfold h g
  rw [neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ (Real.exp_pos _)]

/-- h is the supremum of expected exercise utility over bounded stopping rules started
at (x,q). Y holds the posterior innovations after q. -/
theorem h_is_supremum {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ m₀} {Y : ℝ → Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hY : LearningProcess μ F (variance p.s₀ q) Y) (x : ℝ) :
    IsLUB {U | ∃ τ : Ω → ℝ, IsRule F τ ∧ (∃ T : ℝ, ∀ w, τ w ≤ T) ∧
      U = ∫ w, p.g (x+Y (τ w) w) (q+τ w) ∂μ} (p.h x q) := by
  have hG := value_is_infimum hY (variance_pos p.s_pos hq) p.a_pos.le (x-p.R)
  let A := Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q)))
  have hA : 0 < A := Real.exp_pos _
  have key (τ : Ω → ℝ) (hτ : IsRule F τ) :
      ∫ w, p.g (x+Y (τ w) w) (q+τ w) ∂μ =
      -A*∫ w, ruleLoss p.a (variance p.s₀ q) (x-p.R) Y τ w ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    simp only [g,ruleLoss]
    rw [update p.s_pos hq (hτ.nonneg w),← mul_assoc,neg_mul A,← Real.exp_add]
    have e1 : x+Y (τ w) w-p.R = x-p.R+Y (τ w) w := by ring
    rw [e1]
    congr 3
    unfold a
    ring
  constructor
  · rintro _ ⟨τ,hτ,hT,rfl⟩
    rw [key τ hτ]
    have h1 := hG.1 ⟨τ,hτ,hT,rfl⟩
    exact mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr hA.le)
  · intro U hU
    have h1 : -U/A ≤ minLoss p.a (variance p.s₀ q) (x-p.R) := by
      apply hG.2
      rintro _ ⟨τ,hτ,hT,rfl⟩
      have h2 := hU ⟨τ,hτ,hT,rfl⟩
      rw [key τ hτ] at h2
      rw [div_le_iff₀ hA]
      linarith
    rw [div_le_iff₀ hA] at h1
    change -A*_ ≤ U
    linarith

/-- Proposition 4. -/
theorem proposition_four :
    (0 < p.qbar ↔ p.c < p.s₀/(2*p.γ*p.R)) ∧
    (∀ x q : ℝ, 0 ≤ q → q < p.qbar → p.R ≤ x → p.g x q < p.h x q) ∧
    (∀ x q : ℝ, 0 ≤ q → p.qbar ≤ q → p.h x q = p.g x q) ∧
    (∀ q : ℝ, 0 ≤ q → q < p.qbar → ∃ β : ℝ, β < p.R ∧
      (∀ x, x ≤ β → p.h x q = p.g x q) ∧ (∀ x, β < x → p.g x q < p.h x q) ∧
      p.R-Real.sqrt ((variance p.s₀ q)^4*(p.qbar-q)/(2*p.a*variance p.s₀ p.qbar)) ≤ β) := by
  have hs := p.s_pos
  have ha := p.a_pos
  refine ⟨?_,?_,?_,?_⟩
  · rw [p.active_iff]
    exact horizon_positive hs ha
  · intro x q hq hqb hx
    rw [h_gt_g]
    exact ((stopping_geometry (variance_pos hs hq) ha).1
      ((before_horizon hs ha hq).mp hqb)).1 _ (sub_nonneg.mpr hx)
  · intro x q hq hqb
    rw [h_eq_g]
    apply stop_after_horizon (variance_pos hs hq)
    by_contra! hn
    exact ((before_horizon hs ha hq).mpr hn).not_ge hqb
  · intro q hq hqb
    have hv := (before_horizon hs ha hq).mp hqb
    obtain ⟨β,h0,h1,h2,h3⟩ := ((stopping_geometry (variance_pos hs hq) ha).1 hv).2
    refine ⟨p.R+β,by linarith,?_,?_,?_⟩
    · intro x hx
      rw [h_eq_g]
      exact (h1 _).mpr (by linarith)
    · intro x hx
      rw [h_gt_g]
      exact h2 _ (by linarith)
    · have hsa : 2*p.a < p.s₀ := hv.trans_le (variance_le hs hq)
      obtain ⟨_,e1,e2⟩ := limitQ_active hs ha hsa
      have e3 : 1/(2*p.a)-1/variance p.s₀ q = p.qbar-q := by
        rw [precision hs hq]
        unfold qbar
        rw [e1]
        ring
      have e4 : variance p.s₀ p.qbar = 2*p.a := e2
      rw [e3] at h3
      rw [e4]
      linarith

/-- Theorem 4 and Lemma OA.5. -/
theorem value_monotone {x q : ℝ} (hq : 0 ≤ q) :
    Monotone (fun y => p.h y q) ∧ Monotone (fun y => p.g y q) ∧
    ∀ p' : Params, p'.γ = p.γ → p'.R = p.R → p'.s₀ = p.s₀ → p.κ ≤ p'.κ → p'.F ≤ p.F →
      p'.c ≤ p.c → p.h x q ≤ p'.h x q ∧ p.g x q ≤ p'.g x q := by
  have hv := variance_pos p.s_pos hq
  refine ⟨?_,?_,?_⟩
  · intro y z hyz
    exact mul_le_mul_of_nonpos_left (minLoss_antitone hv p.a (by linarith))
      (neg_nonpos.mpr (Real.exp_pos _).le)
  · intro y z hyz
    exact mul_le_mul_of_nonpos_left (ell_antitone hv (by linarith))
      (neg_nonpos.mpr (Real.exp_pos _).le)
  · intro p' e1 e2 e3 h1 h2 h3
    have hg : 0 < p.γ*p.R := mul_pos p.γ_pos p.R_pos
    have hA : Real.exp (-(p'.γ*p'.R*(p'.κ-p'.F-p'.c*q))) ≤
        Real.exp (-(p.γ*p.R*(p.κ-p.F-p.c*q))) := by
      apply Real.exp_le_exp.mpr
      rw [e1,e2]
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ hg.le
      have := mul_le_mul_of_nonneg_right h3 hq
      linarith
    have ha : p'.a ≤ p.a := by
      unfold a
      rw [e1,e2]
      exact mul_le_mul_of_nonneg_left h3 hg.le
    have hm := minLoss_cost hv ha (x-p.R)
    rw [e2] at hA
    constructor
    · unfold h
      rw [e2,e3,neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul hA hm (minLoss_nonneg hv _ _) (Real.exp_pos _).le)
    · unfold g
      rw [e2,e3,neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hA (ell_pos _ _).le)

/-- Theorem 3. The stopping quantity after entry depends on the parameters only through
γRc and s₀, and falls pathwise in c and in γ. -/
theorem theorem_three {Ω : Type*} {Y : ℝ → Ω → ℝ} {w : Ω} (hY : Continuous fun t => Y t w)
    (m : ℝ) (p' : Params) (hs : p'.s₀ = p.s₀) (ha : p.a ≤ p'.a) :
    firstContact p'.a p'.s₀ m Y w ≤ firstContact p.a p.s₀ m Y w := by
  rw [hs]
  exact firstContact_cost p.s_pos p.a_pos ha m hY

/-- Corollary 5. -/
theorem corollary_five (P : ProcessFamily p.s₀) :
    (∀ m, 0 ≤ P.meanQuantity p.a p.b m ∧ P.meanQuantity p.a p.b m ≤ p.qbar) ∧
    (p.c < p.s₀/(2*p.γ*p.R) → p.F < p.Finf →
      Tendsto (P.meanQuantity p.a p.b) atTop (𝓝 p.qbar)) ∧
    (p.c < p.s₀/(2*p.γ*p.R) → p.Finf ≤ p.F →
      Tendsto (P.meanQuantity p.a p.b) atTop (𝓝 0)) ∧
    (p.s₀/(2*p.γ*p.R) ≤ p.c → ∀ m w, dynQuantity p.a p.b p.s₀ m (P.Y m) w = 0) := by
  have hlim := fun h => P.high_prior_limit (b := p.b) p.s_pos p.a_pos (p.active_iff.mp h)
  refine ⟨fun m => dynamic_mean_bounds (P.learn m) p.s_pos p.a_pos p.b m,
    fun h1 h2 => (hlim h1).1 (p.fee_iff.mp h2),fun h1 h2 => (hlim h1).2 ?_,fun h1 m w => ?_⟩
  · exact not_lt.mp (fun h => h2.not_gt (p.fee_iff.mpr h))
  · apply dynamic_zero_high_cost p.s_pos p.b_nonneg
    exact not_lt.mp (fun h => h1.not_gt (p.active_iff.mpr h))

/-- Theorem 5. -/
theorem theorem_five (P : ProcessFamily p.s₀) {q : ℝ → ℝ}
    (hq : ∀ m, chosen p.s₀ m p.a p.b (q m)) :
    Tendsto (fun m => P.meanQuantity p.a p.b m-q m) atTop (𝓝 0) ∧
    Tendsto (fun m => P.meanQuantity p.a p.b m-q m) atBot (𝓝 0) ∧
    (p.c < p.s₀/(2*p.γ*p.R) → ∀ m, 0 < m →
      deriv (infoValue p.E p.s₀ m p.a p.b)
        (p.qbar*(2*Phi (m/Real.sqrt (p.s₀-2*p.a))-1)) ≤ 0 →
      q m ≤ P.meanQuantity p.a p.b m) := by
  have h := P.quantity_gap_limits p.s_pos p.a_pos p.b_nonneg hq
  refine ⟨h.1,h.2,fun hc m hm hsign => ?_⟩
  exact dynamic_exceeds_static (P.learn m) p.s_pos p.a_pos (p.active_iff.mp hc) hm p.E_pos hsign (hq m)

/-- Theorem 2(iv). The static quantity tends to the information limit if F < F∞ and to zero
if F ≥ F∞. It is zero at every prior mean if c ≥ s₀/(2γR). -/
theorem theorem_two_limit (P : ProcessFamily p.s₀) {q : ℝ → ℝ}
    (hq : ∀ m, chosen p.s₀ m p.a p.b (q m)) :
    (p.c < p.s₀/(2*p.γ*p.R) → p.F < p.Finf → Tendsto q atTop (𝓝 p.qbar)) ∧
    (p.c < p.s₀/(2*p.γ*p.R) → p.Finf ≤ p.F → Tendsto q atTop (𝓝 0)) ∧
    (p.s₀/(2*p.γ*p.R) ≤ p.c → ∀ m, q m = 0) := by
  have hgap := (p.theorem_five P hq).1
  have hdyn := p.corollary_five P
  have hsplit : q = fun m => P.meanQuantity p.a p.b m-(P.meanQuantity p.a p.b m-q m) := by
    funext m; ring
  refine ⟨fun hc hF => ?_,fun hc hF => ?_,fun hc m => ?_⟩
  · rw [hsplit]
    simpa using (hdyn.2.1 hc hF).sub hgap
  · rw [hsplit]
    simpa using (hdyn.2.2.1 hc hF).sub hgap
  · refine zero_dynamic_zero_static (P.learn m) p.s_pos p.a_pos p.b_nonneg ?_ (hq m)
    simp [hdyn.2.2.2 hc m]

/-- Corollary 6. -/
theorem corollary_six (P : ProcessFamily p.s₀) {q : ℝ → ℝ}
    (hq : ∀ m, chosen p.s₀ m p.a p.b (q m)) :
    Tendsto (fun m => P.meanInvestment p.a p.b m/p.γ-P.fixedInvestment (q m) m/p.γ)
      atTop (𝓝 0) ∧
    Tendsto (fun m => P.meanInvestment p.a p.b m/p.γ-P.fixedInvestment (q m) m/p.γ)
      atBot (𝓝 0) := by
  have h := P.investment_gap_limits p.s_pos p.a_pos p.b_nonneg hq
  constructor
  · simpa [sub_div] using h.1.div_const p.γ
  · simpa [sub_div] using h.2.div_const p.γ

end Params

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- After q units the remaining innovations form a learning process with the posterior
variance as its prior variance. Every post-entry result applies at each reached state. -/
theorem LearningProcess.shift {F : Filtration ℝ m₀} {s q : ℝ} {Y : ℝ → Ω → ℝ}
    (hY : LearningProcess μ F s Y) (hs : 0 < s) (hq : 0 ≤ q) :
    LearningProcess μ (⟨fun t => F (q+t),fun _ _ h => F.mono (by linarith),fun t => F.le _⟩ :
      Filtration ℝ m₀) (variance s q) (fun t w => Y (q+t) w-Y q w) where
  adapted t ht := (hY.adapted _ (add_nonneg hq ht)).sub
    ((hY.adapted q hq).mono (F.mono (by linarith)) le_rfl)
  measurable t := (hY.measurable _).sub (hY.measurable _)
  start w := by simp
  paths w := ((hY.paths w).comp (by fun_prop)).sub continuous_const
  law u t hu ht := by
    have h1 := hY.law (q+u) (q+t) (add_nonneg hq hu) (by linarith)
    rw [update hs hq hu,update hs hq (hu.trans ht)]
    rw [← h1]
    congr 1
    funext w
    ring
  indep u t hu ht := by
    have h1 := hY.indep (q+u) (q+t) (add_nonneg hq hu) (by linarith)
    have he : (fun w => Y (q+t) w-Y q w-(Y (q+u) w-Y q w)) =
        fun w => Y (q+t) w-Y (q+u) w := by funext w; ring
    rw [he]
    exact h1

end

end IA
