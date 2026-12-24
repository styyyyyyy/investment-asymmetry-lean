import IA.StaticDynamic

/-! Online Appendix OA.4. Variable cost cq², so the loss factor is exp(b + a q²)
with a = γRc. The dynamic value is an infimum over rules started at q. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-- Value of information with quadratic cost. -/
def quadValue (E s m a b q : ℝ) : ℝ :=
  E*(avgLoss s m 0-if q = 0 then avgLoss s m 0 else Real.exp (b+a*q^2)*avgLoss s m q)

theorem quadValue_pos (E s m a b : ℝ) {q : ℝ} (hq : 0 < q) :
    quadValue E s m a b q = E*(avgLoss s m 0-Real.exp (b+a*q^2)*avgLoss s m q) := by
  simp [quadValue,hq.ne']

/-- Lemma OA.4. -/
theorem quadValue_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (E m a b : ℝ) :
    HasDerivAt (quadValue E s m a b)
      (E*(Real.exp (b+a*q^2)*(variance s q*Jpart s m q/2-2*a*q*Hpart s m q))) q := by
  have h := (quadratic_marginal hs hq m (avgLoss s m 0) b a).const_mul E
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with x hx
  rw [quadValue_pos _ _ _ _ _ hx,closedGain,avgLoss_closed hs hx]
  ring

/-- Proposition OA.1 on positive quantities. -/
theorem quadValue_concave {E s m a : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (b : ℝ) : StrictConcaveOn ℝ (Ioi 0) (quadValue E s m a b) := by
  have h := quadratic_concavity hs hm ha (avgLoss s m 0) b
  refine ⟨h.1,fun x hx y hy hxy c d hc hd hcd => ?_⟩
  have h1 := h.2 hx hy hxy hc hd hcd
  have hz : 0 < c • x+d • y := h.1 hx hy hc.le hd.le hcd
  have he (t : ℝ) (ht : 0 < t) :
      quadValue E s m a b t = E*closedGain s m (avgLoss s m 0) (fun x => b+a*x^2) t := by
    rw [quadValue_pos _ _ _ _ _ ht,closedGain,avgLoss_closed hs ht]
    ring
  rw [he x hx,he y hy,he _ hz]
  simp only [smul_eq_mul] at h1 ⊢
  have h2 := mul_lt_mul_of_pos_left h1 hE
  linarith

/-- Proposition OA.1 with no fixed cost, including the endpoint. -/
theorem quadValue_concave_no_fee {E s m a : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : 0 ≤ m)
    (ha : 0 ≤ a) : StrictConcaveOn ℝ (Ici 0) (quadValue E s m a 0) := by
  have he : quadValue E s m a 0 = fun q =>
      E*(avgLoss s m 0-Real.exp (a*q^2)*avgLoss s m q) := by
    funext q
    by_cases h : q = 0
    · subst h; simp [quadValue]
    · simp [quadValue,h]
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
  · rw [he]
    have := avgLoss_continuous hs m
    fun_prop
  · rw [interior_Ici]
    have h := slope_order (s := s) (m := m) (D := fun x => 0+a*x^2) (L := fun x => 2*a*x) hs hm
      (fun q _ => by
        convert (((hasDerivAt_id q).pow 2).const_mul a).const_add 0 using 1
        norm_num
        ring)
      (fun q _ => ⟨2*a,by simpa using (hasDerivAt_id q).const_mul (2*a),by positivity⟩)
    intro x hx y hy hxy
    rw [(quadValue_deriv hs hx E m a 0).deriv,(quadValue_deriv hs hy E m a 0).deriv]
    exact mul_lt_mul_of_pos_left (h hx hy hxy) hE

/-- Theorem OA.1. Ranking is independent of E = exp(-γRκ), the fee does not rank
positive quantities, and the best positive quantity falls strictly with cost. -/
theorem quad_static_properties {s m : ℝ} (hs : 0 < s) :
    (∀ E a b q t : ℝ, 0 < E → (quadValue E s m a b q ≤ quadValue E s m a b t ↔
      quadValue 1 s m a b q ≤ quadValue 1 s m a b t)) ∧
    (∀ E a b d q t : ℝ, 0 < E → 0 < q → 0 < t →
      (quadValue E s m a b q ≤ quadValue E s m a b t ↔
        quadValue E s m a d q ≤ quadValue E s m a d t)) ∧
    (∀ E a c b d q t : ℝ, 0 < E → a < c → 0 < q → 0 < t →
      (∀ u, 0 < u → quadValue E s m a b u ≤ quadValue E s m a b q) →
      (∀ u, 0 < u → quadValue E s m c d u ≤ quadValue E s m c d t) → t < q) := by
  have key (E a b q t : ℝ) (hE : 0 < E) (hq : 0 < q) (ht : 0 < t) :
      quadValue E s m a b q ≤ quadValue E s m a b t ↔
      Real.exp (a*t^2)*avgLoss s m t ≤ Real.exp (a*q^2)*avgLoss s m q := by
    rw [quadValue_pos _ _ _ _ _ hq,quadValue_pos _ _ _ _ _ ht,mul_le_mul_iff_right₀ hE,
      sub_le_sub_iff_left,Real.exp_add,Real.exp_add,mul_assoc,mul_assoc,rank_scale]
  refine ⟨?_,?_,?_⟩
  · intro E a b q t hE
    simp only [quadValue]
    rw [mul_le_mul_iff_right₀ hE,one_mul,one_mul]
  · intro E a b d q t hE hq ht
    rw [key _ _ _ _ _ hE hq ht,key _ _ _ _ _ hE hq ht]
  · intro E a c b d q t hE hac hq ht h1 h2
    have g1 := (key E a b t q hE ht hq).mp (h1 t ht)
    have g2 := (key E c d q t hE hq ht).mp (h2 q hq)
    have pq := avgLoss_pos m hs hq
    have pt := avgLoss_pos m hs ht
    have foc (r a b : ℝ) (hr : 0 < r)
        (h : ∀ u, 0 < u → quadValue E s m a b u ≤ quadValue E s m a b r) :
        variance s r*Jpart s m r/2-2*a*r*Hpart s m r = 0 := by
      have hl : IsLocalMax (quadValue E s m a b) r := by
        filter_upwards [Ioi_mem_nhds hr] with u hu
        exact h u hu
      have h3 := hl.hasDerivAt_eq_zero (quadValue_deriv hs hr E m a b)
      have h4 := (mul_eq_zero.mp h3).resolve_left hE.ne'
      exact (mul_eq_zero.mp h4).resolve_left (Real.exp_pos _).ne'
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · subst he
      have f1 := foc q a b hq h1
      have f2 := foc q c d hq h2
      have hH := Hpart_pos hs hq m
      have : 0 < (c-a)*(2*q*Hpart s m q) := mul_pos (by linarith) (by positivity)
      linarith
    · have e (r : ℝ) : Real.exp (c*r^2)*avgLoss s m r =
          Real.exp ((c-a)*r^2)*(Real.exp (a*r^2)*avgLoss s m r) := by
        rw [← mul_assoc,← Real.exp_add]
        congr 2
        ring
      rw [e t,e q] at g2
      have h5 : q^2 < t^2 := pow_lt_pow_left₀ hl hq.le (by norm_num)
      have h6 := mul_lt_mul_of_pos_right
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h5 (sub_pos.mpr hac)))
        (mul_pos (Real.exp_pos (a*q^2)) pq)
      have h7 := mul_le_mul_of_nonneg_left g1 (Real.exp_pos ((c-a)*t^2)).le
      linarith

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ m₀} {s : ℝ} {Y : ℝ → Ω → ℝ}

/-- Loss from an extra quantity τ after q, for a cumulative cost K. -/
def costLoss (K : ℝ → ℝ) (a s q m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp (a*(K (q+τ w)-K q))*ell (variance s (τ w)) (m+Y (τ w) w)

/-- Stopping is optimal at a state for cost K, among all bounded rules. -/
def CostContact (μ : Measure Ω) (F : Filtration ℝ m₀) (K : ℝ → ℝ) (a s q m : ℝ)
    (Y : ℝ → Ω → ℝ) : Prop :=
  ∀ τ : Ω → ℝ, IsRule F τ → (∃ T : ℝ, ∀ w, τ w ≤ T) →
    ell s m ≤ ∫ w, costLoss K a s q m Y τ w ∂μ

theorem costLoss_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) {K : ℝ → ℝ}
    (hK : Continuous K) (hmono : MonotoneOn K (Ici 0)) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    Integrable (costLoss K a s q m Y τ) μ := by
  have hm := ruleLoss_measurable hY h.measurable 0 m
  have he : costLoss K a s q m Y τ = fun w =>
      Real.exp (a*(K (q+τ w)-K q))*ruleLoss 0 s m Y τ w := by
    funext w
    simp [costLoss,ruleLoss]
  rw [he]
  apply (integrable_const (Real.exp (a*(K (q+T)-K q)))).mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ hm
    have := hK.measurable.comp (measurable_const.add h.measurable : Measurable fun w => q+τ w)
    exact ((this.sub_const _).const_mul _).exp
  · refine Eventually.of_forall fun w => ?_
    have h0 := h.nonneg w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (ruleLoss_nonneg _ _ _ _ _ _))]
    have h1 := ruleLoss_le hs le_rfl h0 (hT w) m Y
    rw [zero_mul,Real.exp_zero] at h1
    have h2 := hmono (show q+τ w ∈ Ici (0:ℝ) from add_nonneg hq h0)
      (show q+T ∈ Ici (0:ℝ) from add_nonneg hq (h0.trans (hT w))) (by linarith [hT w])
    calc _ ≤ Real.exp (a*(K (q+τ w)-K q))*1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [mul_one]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)

/-- The stopping region grows with the cost index, for any nondecreasing variable cost. -/
theorem cost_contact_mono (hY : LearningProcess μ F s Y) (hs : 0 < s) {K : ℝ → ℝ}
    (hK : Continuous K) (hmono : MonotoneOn K (Ici 0)) {a c q : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hq : 0 ≤ q) (m : ℝ) (h : CostContact μ F K a s q m Y) : CostContact μ F K c s q m Y := by
  rintro τ hτ ⟨T,hT⟩
  refine (h τ hτ ⟨T,hT⟩).trans ?_
  apply integral_mono (costLoss_integrable hY hs hK hmono ha hq hτ hT m)
    (costLoss_integrable hY hs hK hmono (ha.trans hac) hq hτ hT m)
  intro w
  apply mul_le_mul_of_nonneg_right _ (ell_pos _ _).le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right hac
  have := hmono (show q ∈ Ici (0:ℝ) from hq)
    (show q+τ w ∈ Ici (0:ℝ) from add_nonneg hq (hτ.nonneg w)) (by linarith [hτ.nonneg w])
  linarith

/-- With quadratic cost, stopping is optimal once s_q ≤ 4aq. -/
theorem quadratic_horizon (hY : LearningProcess μ F s Y) (hs : 0 < s) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (h : s ≤ 2*(2*a*q)) (m : ℝ) :
    CostContact μ F (fun x => x^2) a s q m Y := by
  rintro τ hτ ⟨T,hT⟩
  have h0 : 0 ≤ 2*a*q := by positivity
  rw [← stop_after_horizon hs h m]
  refine (rule_lower hY hs h0 hτ hT m).trans ?_
  have hK : MonotoneOn (fun x : ℝ => x^2) (Ici 0) := fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2
  apply integral_mono (ruleLoss_integrable hY hs h0 hτ hT m)
    (costLoss_integrable hY hs (by fun_prop) hK ha hq hτ hT m)
  intro w
  apply mul_le_mul_of_nonneg_right _ (ell_pos _ _).le
  apply Real.exp_le_exp.mpr
  have : a*((q+τ w)^2-q^2) = 2*a*q*τ w+a*(τ w)^2 := by ring
  simp only [this]
  have := mul_nonneg ha (sq_nonneg (τ w))
  linarith

end

/-- Theorem OA.2. S and S' are the sets of quantities on one signal path where stopping is
optimal at the lower and the higher cost index. The first stopping quantity falls. -/
theorem quadratic_path_order {S S' : Set ℝ} (hsub : S ⊆ S') (hne : S.Nonempty)
    (hpos : ∀ t ∈ S', 0 ≤ t) : sInf S' ≤ sInf S :=
  csInf_le_csInf ⟨0,hpos⟩ hne hsub

end IA
