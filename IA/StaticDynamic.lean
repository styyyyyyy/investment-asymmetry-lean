import IA.Contact

/-! Section 5: entry, expected quantities and expected investment. b = γRF. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-- Starting pays only if it is strictly better than no information. -/
def Enters (a b s m : ℝ) : Prop := Real.exp b*minLoss a s m < ell s m

theorem static_implies_entry {a b s m q : ℝ} (hs : 0 < s) (hq : 0 < q)
    (h : chosen s m a b q) : Enters a b s m := by
  have h1 := entry_strict h hq
  simp only [totalLoss,if_neg hq.ne',if_true,paidLoss,ell_avgLoss] at h1
  have h2 := mul_le_mul_of_nonneg_left (minLoss_le_wait hs hq a m) (Real.exp_pos b).le
  have h3 : Real.exp b*waitLoss s m a q = Real.exp (b+a*q)*avgLoss s m q := by
    rw [waitLoss,← mul_assoc,← Real.exp_add]
  rw [h3] at h2
  exact h2.trans_lt h1

theorem entry_static {a b s m t : ℝ} (ht : 0 < t)
    (h : Real.exp (b+a*t)*avgLoss s m t < ell s m) {q : ℝ} (hc : chosen s m a b q) : 0 < q :=
  (entry_iff hc).mpr ⟨t,ht,by simpa [paidLoss,ell_avgLoss] using h⟩

/-- Entry is impossible once the horizon is zero. -/
theorem no_entry_high_cost {a b s : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (h : s ≤ 2*a) (m : ℝ) :
    ¬ Enters a b s m := by
  unfold Enters
  rw [stop_after_horizon hs h m,not_lt]
  exact le_mul_of_one_le_left (ell_pos s m).le (Real.one_le_exp_iff.mpr hb)

theorem no_entry_low_prior {a b s m : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (hm : m < -Real.sqrt (s^4*(1/(2*a)-1/s)/(2*a*(2*a)))) : ¬ Enters a b s m := by
  have h1 : minLoss a s m = ell s m := by
    rcases le_or_gt s (2*a) with h | h
    · exact stop_after_horizon hs h m
    · obtain ⟨β,_,h2,_,h3⟩ := ((stopping_geometry hs ha).1 h).2
      exact (h2 m).mpr (hm.le.trans h3)
  unfold Enters
  rw [h1,not_lt]
  exact le_mul_of_one_le_left (ell_pos s m).le (Real.one_le_exp_iff.mpr hb)

/-! ### Limiting value of entry -/

/-- Gross gain net of variable cost at the information limit, in units of γR. -/
def entryValue (s a : ℝ) : ℝ := Real.log (1+s*limitQ s a)/2-a*limitQ s a

theorem entry_high_prior {a b s : ℝ} (hs : 0 < s) (hQ : 0 < limitQ s a)
    (hb : b < entryValue s a) :
    ∀ᶠ m in atTop, Real.exp (b+a*limitQ s a)*avgLoss s m (limitQ s a) < ell s m := by
  have hr := root_pos hs hQ
  have h1 := (loss_ratio_top hs hQ).const_mul (Real.exp (b+a*limitQ s a))
  have h2 : Real.exp (b+a*limitQ s a)*(1/rootA s (limitQ s a)) < 1 := by
    rw [mul_one_div,div_lt_one hr]
    have h3 : rootA s (limitQ s a) = Real.exp (Real.log (1+s*limitQ s a)/2) := by
      rw [← Real.log_sqrt (by positivity),Real.exp_log (show 0 < Real.sqrt (1+s*limitQ s a) from hr)]
      rfl
    rw [h3]
    apply Real.exp_lt_exp.mpr
    unfold entryValue at hb
    linarith
  filter_upwards [h1.eventually (Iio_mem_nhds h2)] with m hm
  have h0 := ell_pos s m
  have hm' : Real.exp (b+a*limitQ s a)*(avgLoss s m (limitQ s a)/avgLoss s m 0) < 1 := hm
  rw [ell_avgLoss,← mul_div_assoc,div_lt_one h0] at hm'
  exact hm'

/-- Gaussian average of the uncensored exponential. -/
theorem uncensored_step {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (m : ℝ) :
    Integrable (fun z => weight (variance s t) (m+exposure s t*z)) stdLaw ∧
    ∫ z, weight (variance s t) (m+exposure s t*z) ∂stdLaw = weight s m/rootA s t := by
  have hv := variance_pos hs ht.le
  have he (y : ℝ) : weight (variance s t) y = ell (variance s t) y+ell (variance s t) (-y)-1 := by
    rcases le_total 0 y with h | h
    · rw [ell_high h,ell_low (neg_nonpos.mpr h)]
      ring
    · rw [ell_low h,ell_high (neg_nonneg.mpr h)]
      simp [weight]
  have i1 := ell_class.integrable hv m (exposure s t)
  have i2 : Integrable (fun z => ell (variance s t) (-m+(-exposure s t)*z)) stdLaw :=
    ell_class.integrable hv (-m) (-exposure s t)
  have hfun : (fun z => weight (variance s t) (m+exposure s t*z)) = fun z =>
      (ell (variance s t) (m+exposure s t*z)+ell (variance s t) (-m+(-exposure s t)*z))-1 := by
    funext z
    rw [he]
    congr 3
    ring
  refine ⟨by rw [hfun]; exact (i1.add i2).sub (integrable_const _),?_⟩
  have i12 : Integrable (fun z => ell (variance s t) (m+exposure s t*z)+
      ell (variance s t) (-m+(-exposure s t)*z)) stdLaw := i1.add i2
  rw [hfun,integral_sub i12 (integrable_const _),integral_add i1 i2]
  have e1 (x : ℝ) : ∫ z, ell (variance s t) (x+exposure s t*z) ∂stdLaw = avgLoss s x t := by
    simp only [avgLoss,kernelLoss,ell,max_eq_left ht.le]
  have e2 : ∫ z, ell (variance s t) (-m+(-exposure s t)*z) ∂stdLaw = avgLoss s (-m) t := by
    rw [← e1]
    have h1 := gaussian_compose (ell_class.cont_mean hv)
      (fun x => by rw [abs_of_pos (ell_pos _ _)]; exact ell_le_one hv x)
      (p := 0) (q := -exposure s t) (r := exposure s t) (by ring) (-m)
    simpa using h1
  rw [e1,e2,avgLoss_closed hs ht,avgLoss_closed hs ht]
  have d1 : dArg s (-m) t = -dArg s m t := by unfold dArg zArg; ring
  have d2 : zArg s (-m) t = -zArg s m t := by unfold zArg; ring
  have d3 : weight s (-m) = weight s m := by simp [weight]
  unfold Hpart Jpart
  rw [d1,d2,d3,Phi_neg,Phi_neg]
  simp only [integral_const,probReal_univ,one_smul]
  ring

/-- For priors at or above the threshold, no rule beats the entry value. -/
theorem minLoss_lower_high {a s m : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s) (hm : 0 ≤ m) :
    Real.exp (-entryValue s a)*ell s m ≤ minLoss a s m := by
  obtain ⟨hQ,_,hvQ⟩ := limitQ_active hs ha hsa
  let Q := limitQ s a
  let c := Real.exp (-entryValue s a)
  apply le_minLoss
  intro δ hδ n
  have hv (k : ℕ) : 0 < variance s (k*δ) := variance_pos hs (by positivity)
  let U := fun (k : ℕ) (x : ℝ) => c*rootA s (k*δ)*weight (variance s (k*δ)) x
  have hcoef (k : ℕ) : c*rootA s (k*δ) ≤ Real.exp (a*(k*δ)) := by
    have hk : 0 ≤ (k:ℝ)*δ := by positivity
    have hp : 0 < 1+s*(k*δ) := by positivity
    have h1 : rootA s (k*δ) = Real.exp (Real.log (1+s*(k*δ))/2) := by
      rw [← Real.log_sqrt hp.le,Real.exp_log (Real.sqrt_pos.mpr hp)]
      rfl
    simp only [c]
    rw [h1,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpQ : 0 < 1+s*Q := by positivity
    have h2 := Real.log_le_sub_one_of_pos (div_pos hp hpQ)
    rw [Real.log_div hp.ne' hpQ.ne'] at h2
    have h3 : (1+s*(k*δ))/(1+s*Q)-1 = variance s Q*(k*δ-Q) := by
      unfold variance
      field_simp
      ring
    rw [h3,hvQ] at h2
    unfold entryValue
    change -(Real.log (1+s*Q)/2-a*Q)+_ ≤ _
    linarith
  have h := gridLoss_lower (a := a) hs hδ.le U ?_ ?_ ?_ n 0 m
  · have hv0 : variance s 0 = s := by simp [variance]
    have hr0 : rootA s 0 = 1 := by simp [rootA]
    simpa [U,hv0,hr0,ell_high hm] using h
  · intro k x
    have hw : weight (variance s (k*δ)) x ≤ ell (variance s (k*δ)) x := by
      rcases le_total 0 x with h | h
      · rw [ell_high h]
      · rw [ell_low h]
        unfold weight
        apply Real.exp_le_one_iff.mpr
        rw [neg_div]
        have := hv k
        exact neg_nonpos.mpr (by positivity)
    exact mul_le_mul (hcoef k) hw (weight_pos _ _).le (Real.exp_pos _).le
  · intro k x
    have h1 := (uncensored_step (hv k) hδ x).2
    rw [grid_variance hs hδ.le k] at h1
    simp only [U]
    rw [integral_const_mul,h1]
    apply le_of_eq
    have hk : 0 ≤ (k:ℝ)*δ := by positivity
    have h2 : rootA s ((k+1:ℕ)*δ) = rootA s (k*δ)*rootA (variance s (k*δ)) δ := by
      unfold rootA
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      unfold variance
      have : 0 < 1+s*(k*δ) := by positivity
      push_cast
      field_simp
      ring
    have hr := root_pos (hv k) hδ
    rw [h2]
    field_simp
  · intro k x
    have h1 := (uncensored_step (hv k) hδ x).1
    rw [grid_variance hs hδ.le k] at h1
    exact h1.const_mul _

theorem no_entry_high_fee {a b s m : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s) (hm : 0 ≤ m)
    (hb : entryValue s a ≤ b) : ¬ Enters a b s m := by
  unfold Enters
  rw [not_lt]
  have h := mul_le_mul_of_nonneg_left (minLoss_lower_high hs ha hsa hm) (Real.exp_pos b).le
  refine le_trans ?_ h
  rw [← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (ell_pos s m).le (Real.one_le_exp_iff.mpr (by linarith))

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ m₀} {s a b m : ℝ} {Y : ℝ → Ω → ℝ}

open Classical in
/-- Dynamic quantity including the entry decision, with no entry at a tie. -/
def dynQuantity (a b s m : ℝ) (Y : ℝ → Ω → ℝ) (w : Ω) : ℝ :=
  if Enters a b s m then firstContact a s m Y w else 0

omit [IsProbabilityMeasure μ] in
theorem dyn_bounds (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (b m : ℝ) (w : Ω) :
    0 ≤ dynQuantity a b s m Y w ∧ dynQuantity a b s m Y w ≤ limitQ s a := by
  unfold dynQuantity
  split
  · exact firstContact_bounds hs ha m (hY.paths w)
  · exact ⟨le_rfl,limitQ_nonneg s a⟩

theorem dyn_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (b m : ℝ) :
    Integrable (dynQuantity a b s m Y) μ := by
  unfold dynQuantity
  by_cases h : Enters a b s m
  · simp only [if_pos h]
    exact firstContact_integrable hY hs ha m
  · simp only [if_neg h]
    exact integrable_const _

omit [IsProbabilityMeasure μ] in
/-- Entry means a strictly positive quantity on every path. -/
theorem entry_positive (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (h : Enters a b s m) (w : Ω) : 0 < firstContact a s m Y w := by
  have h1 := (firstContact_least hs ha m (hY.paths w)).1
  apply lt_of_le_of_ne h1.1
  intro h0
  have h2 := h1.2
  rw [← h0,hY.start,add_zero] at h2
  have hv0 : variance s 0 = s := by simp [variance]
  rw [hv0] at h2
  have h3 : minLoss a s m = ell s m := h2
  unfold Enters at h
  rw [h3] at h
  exact h.not_ge (le_mul_of_one_le_left (ell_pos s m).le (Real.one_le_exp_iff.mpr hb))

/-- Lemma 6. -/
theorem zero_dynamic_zero_static (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hb : 0 ≤ b) (hzero : ∫ w, dynQuantity a b s m Y w ∂μ = 0) {q : ℝ}
    (h : chosen s m a b q) : q = 0 := by
  rcases h.1.eq_or_lt with h0 | h0
  · exact h0.symm
  exfalso
  have he := static_implies_entry hs h0 h
  have h1 := (integral_eq_zero_iff_of_nonneg
    (fun w => (dyn_bounds hY hs ha b m w).1) (dyn_integrable hY hs ha b m)).mp hzero
  have h2 : ∀ᵐ _w ∂μ, False := by
    filter_upwards [h1] with w hw
    have h3 := entry_positive hY hs ha hb he w
    unfold dynQuantity at hw
    rw [if_pos he] at hw
    exact h3.ne' hw
  simp at h2
  exact IsProbabilityMeasure.ne_zero μ h2

/-- Theorem 5(ii). The condition is the sign of the static marginal value at q_A. -/
theorem dynamic_exceeds_static (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) (hm : 0 < m) {E : ℝ} (hE : 0 < E)
    (hsign : deriv (infoValue E s m a b)
      (limitQ s a*(2*Phi (m/Real.sqrt (s-2*a))-1)) ≤ 0) {q : ℝ} (h : chosen s m a b q) :
    q ≤ ∫ w, dynQuantity a b s m Y w ∂μ := by
  rcases h.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact integral_nonneg fun w => (dyn_bounds hY hs ha b m w).1
  have he := static_implies_entry hs h0 h
  have hdyn : dynQuantity a b s m Y = firstContact a s m Y := by
    funext w
    simp only [dynQuantity,if_pos he]
  rw [hdyn]
  refine le_trans ?_ (expected_quantity_bounds hY hs ha hsa m).1
  obtain ⟨hQ,_,_⟩ := limitQ_active hs ha hsa
  have hσ : 0 < Real.sqrt (s-2*a) := Real.sqrt_pos.mpr (by linarith)
  have hp : 1/2 < Phi (m/Real.sqrt (s-2*a)) := by
    rw [← Phi_zero]
    exact Phi_strictMono (by positivity)
  have hqA : 0 < limitQ s a*(2*Phi (m/Real.sqrt (s-2*a))-1) :=
    mul_pos hQ (by linarith)
  have hmax : IsLocalMax (infoValue E s m a b) q := by
    filter_upwards [Ioi_mem_nhds h0] with t ht
    unfold infoValue
    exact mul_le_mul_of_nonneg_left (by linarith [h.2.1 t (le_of_lt ht)]) hE.le
  exact static_cut (infoValue_deriv_order hE hs hm.le b) h0 hqA hmax.deriv_eq_zero hsign

/-- Corollary 5, uniform bounds. -/
theorem dynamic_mean_bounds (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (b m : ℝ) :
    0 ≤ ∫ w, dynQuantity a b s m Y w ∂μ ∧ ∫ w, dynQuantity a b s m Y w ∂μ ≤ limitQ s a :=
  quantity_bounds (dyn_integrable hY hs ha b m)
    (Eventually.of_forall fun w => (dyn_bounds hY hs ha b m w).1)
    (Eventually.of_forall fun w => (dyn_bounds hY hs ha b m w).2)

end

/-- Corollary 5, last case. -/
theorem dynamic_zero_high_cost {Ω : Type*} {s a b : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (h : s ≤ 2*a) (m : ℝ) (Y : ℝ → Ω → ℝ) (w : Ω) : dynQuantity a b s m Y w = 0 := by
  unfold dynQuantity
  rw [if_neg (no_entry_high_cost hs hb h m)]

/-- One learning process per prior mean. The probability space may change with it. -/
structure ProcessFamily (s : ℝ) where
  Ω : ℝ → Type
  meas : ∀ m, MeasurableSpace (Ω m)
  μ : ∀ m, @Measure (Ω m) (meas m)
  F : ∀ m, @Filtration (Ω m) ℝ _ (meas m)
  Y : ∀ m, ℝ → Ω m → ℝ
  prob : ∀ m, @IsProbabilityMeasure (Ω m) (meas m) (μ m)
  learn : ∀ m, @LearningProcess (Ω m) (meas m) (μ m) (F m) s (Y m)

namespace ProcessFamily
variable {s : ℝ} (P : ProcessFamily s)
instance (m : ℝ) : MeasurableSpace (P.Ω m) := P.meas m
instance (m : ℝ) : IsProbabilityMeasure (P.μ m) := P.prob m

/-- Expected dynamic quantity at prior excess mean m. -/
def meanQuantity (a b m : ℝ) : ℝ := ∫ w, dynQuantity a b s m (P.Y m) w ∂P.μ m

theorem high_prior_entry {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s)
    (hb : b < entryValue s a) : ∀ᶠ m in atTop, Enters a b s m := by
  obtain ⟨hQ,_,_⟩ := limitQ_active hs ha hsa
  filter_upwards [entry_high_prior hs hQ hb] with m hm
  have h2 := mul_le_mul_of_nonneg_left (minLoss_le_wait hs hQ a m) (Real.exp_pos b).le
  refine h2.trans_lt ?_
  rw [waitLoss,← mul_assoc,← Real.exp_add]
  exact hm

/-- Corollary 5, high-prior limits. The tie b = entryValue belongs to no entry. -/
theorem high_prior_limit {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s) :
    (b < entryValue s a → Tendsto (P.meanQuantity a b) atTop (𝓝 (limitQ s a))) ∧
    (entryValue s a ≤ b → Tendsto (P.meanQuantity a b) atTop (𝓝 0)) := by
  constructor
  · intro hb
    have hσ : 0 < Real.sqrt (s-2*a) := Real.sqrt_pos.mpr (by linarith)
    have h1 : Tendsto (fun m => limitQ s a*(2*Phi (m/Real.sqrt (s-2*a))-1)) atTop
        (𝓝 (limitQ s a*(2*1-1))) :=
      (((Phi_top.comp (tendsto_id.atTop_div_const hσ)).const_mul 2).sub_const 1).const_mul _
    rw [show limitQ s a*(2*1-1) = limitQ s a by ring] at h1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    · filter_upwards [high_prior_entry hs ha hsa hb] with m hm
      have hdyn : dynQuantity a b s m (P.Y m) = firstContact a s m (P.Y m) := by
        funext w
        simp only [dynQuantity,if_pos hm]
      unfold meanQuantity
      rw [hdyn]
      exact (expected_quantity_bounds (P.learn m) hs ha hsa m).1
    · exact Eventually.of_forall fun m => (dynamic_mean_bounds (P.learn m) hs ha b m).2
  · intro hb
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    simp [meanQuantity,dynQuantity,if_neg (no_entry_high_fee hs ha hsa hm hb)]

/-- Static quantities along the same priors. -/
theorem static_high_limit {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hsa : 2*a < s)
    {q : ℝ → ℝ} (hq : ∀ m, chosen s m a b (q m)) :
    (b < entryValue s a → Tendsto q atTop (𝓝 (limitQ s a)) ∧
      (∀ᶠ m in atTop, 0 < q m) ∧ Tendsto (fun m => m*(limitQ s a-q m)) atTop (𝓝 0)) ∧
    (entryValue s a ≤ b → ∀ᶠ m in atTop, q m = 0) := by
  obtain ⟨hQ,heQ,_⟩ := limitQ_active hs ha hsa
  constructor
  · intro h
    have hpos : ∀ᶠ m in atTop, 0 < q m := by
      filter_upwards [entry_high_prior hs hQ h] with m hm
      exact entry_static hQ hm (hq m)
    have h1 := static_high_prior hs ha hsa (b := fun _ => b) (q := q)
      (by filter_upwards [hpos] with m hm; exact ⟨hm,hq m⟩)
    rw [← heQ] at h1
    exact ⟨h1.1,hpos,h1.2⟩
  · intro h
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    rcases (hq m).1.eq_or_lt with h0 | h0
    · exact h0.symm
    · exact absurd (static_implies_entry hs h0 (hq m)) (no_entry_high_fee hs ha hsa hm h)

theorem both_zero_low {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    {q : ℝ → ℝ} (hq : ∀ m, chosen s m a b (q m)) :
    ∀ᶠ m in atBot, ¬ Enters a b s m ∧ q m = 0 := by
  filter_upwards [eventually_lt_atBot
    (-Real.sqrt (s^4*(1/(2*a)-1/s)/(2*a*(2*a))))] with m hm
  have h1 := no_entry_low_prior hs ha hb hm
  refine ⟨h1,?_⟩
  rcases (hq m).1.eq_or_lt with h0 | h0
  · exact h0.symm
  · exact absurd (static_implies_entry hs h0 (hq m)) h1

/-- Theorem 5(i). -/
theorem quantity_gap_limits {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    {q : ℝ → ℝ} (hq : ∀ m, chosen s m a b (q m)) :
    Tendsto (fun m => P.meanQuantity a b m-q m) atTop (𝓝 0) ∧
    Tendsto (fun m => P.meanQuantity a b m-q m) atBot (𝓝 0) := by
  constructor
  · rcases le_or_gt s (2*a) with h | h
    · apply tendsto_const_nhds.congr
      intro m
      have h1 : q m = 0 := by
        rcases (hq m).1.eq_or_lt with h0 | h0
        · exact h0.symm
        · exact absurd (static_implies_entry hs h0 (hq m)) (no_entry_high_cost hs hb h m)
      simp [meanQuantity,dynamic_zero_high_cost hs hb h,h1]
    · have hd := P.high_prior_limit (b := b) hs ha h
      have hst := static_high_limit hs ha h hq
      rcases lt_or_ge b (entryValue s a) with h1 | h1
      · simpa using (hd.1 h1).sub (hst.1 h1).1
      · have h2 : Tendsto q atTop (𝓝 0) :=
          tendsto_const_nhds.congr' (by filter_upwards [hst.2 h1] with m hm; exact hm.symm)
        simpa using (hd.2 h1).sub h2
  · apply tendsto_const_nhds.congr'
    filter_upwards [both_zero_low hs ha hb hq] with m hm
    simp [meanQuantity,dynQuantity,if_neg hm.1,hm.2]

end ProcessFamily

/-- Proposition 5. Entry sets are nested, so exit costs are ordered. -/
theorem exit_cost_order {s b m : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    let S := {a : ℝ | 0 < a ∧ chosen s m a b 0}
    let D := {a : ℝ | 0 < a ∧ ¬ Enters a b s m}
    sInf S ≤ sInf D ∧ sInf D ≤ s/2 ∧ (∀ a, s/2 ≤ a → a ∈ S ∧ a ∈ D) := by
  intro S D
  have hsub : D ⊆ S := by
    rintro a ⟨ha,h⟩
    refine ⟨ha,?_⟩
    obtain ⟨q,h0,h1,h2⟩ := least_static_quantity hs ha hb m
    have hc : chosen s m a b q := ⟨h0,h1,h2⟩
    rcases h0.eq_or_lt with he | hl
    · rwa [← he] at hc
    · exact absurd (static_implies_entry hs hl hc) h
  have hhigh (a : ℝ) (h : s/2 ≤ a) : a ∈ D :=
    ⟨by linarith,no_entry_high_cost hs hb (by linarith) m⟩
  have h1 := exit_bounds hsub (hhigh (s/2) le_rfl) (fun x hx => hx.1.le)
  exact ⟨h1.1,h1.2,fun a h => ⟨hsub (hhigh a h),hhigh a h⟩⟩

/-! ### Expected investment -/

/-- Optimal investment at a state, in units of 1/γ. -/
def exposureAt (v m : ℝ) : ℝ := max m 0/v

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ m₀} {s a : ℝ} {Y : ℝ → Ω → ℝ}

theorem process_square (hY : LearningProcess μ F s Y) (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun w => (Y t w)^2) μ ∧ ∫ w, (Y t w)^2 ∂μ = s-variance s t := by
  have h0 : (fun w => Y t w-Y 0 w) = Y t := by funext w; rw [hY.start,sub_zero]
  have hl := increment_law hY hs le_rfl ht
  rw [h0,sub_zero] at hl
  have hv0 : variance s 0 = s := by simp [variance]
  rw [hv0] at hl
  have hσ := exposure_sq hs ht
  have hi : Integrable (fun z : ℝ => (exposure s t*z)^2) stdLaw := by
    simp_rw [mul_pow]
    exact (std_pow_integrable 2).const_mul _
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y^2) (μ.map (Y t)) := by fun_prop
  constructor
  · have h1 : Integrable (fun y : ℝ => y^2) (μ.map (Y t)) := by
      rw [hl,integrable_map_measure (by fun_prop) (by fun_prop)]
      exact hi
    exact h1.comp_measurable (hY.measurable t)
  · rw [← integral_map (hY.measurable t).aemeasurable hmeas,hl,
      integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul,std_moment_two,mul_one,hσ]

theorem process_mean (hY : LearningProcess μ F s Y) (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (Y t) μ ∧ ∫ w, Y t w ∂μ = 0 := by
  have h0 : (fun w => Y t w-Y 0 w) = Y t := by funext w; rw [hY.start,sub_zero]
  have hl := increment_law hY hs le_rfl ht
  rw [h0,sub_zero] at hl
  have h1 : Integrable (fun z : ℝ => z) stdLaw := by simpa using std_pow_integrable 1
  constructor
  · have h2 : Integrable (fun y : ℝ => y) (μ.map (Y t)) := by
      rw [hl,integrable_map_measure (by fun_prop) (by fun_prop)]
      exact h1.const_mul _
    exact h2.comp_measurable (hY.measurable t)
  · rw [← integral_map (f := fun y : ℝ => y) (hY.measurable t).aemeasurable (by fun_prop),hl,
      integral_map (by fun_prop) (by fun_prop),integral_const_mul,std_moment_one,mul_zero]

/-- Expected positive part at a deterministic quantity. -/
theorem positive_mean_bounds (hY : LearningProcess μ F s Y) (hs : 0 < s) {t m : ℝ}
    (ht : 0 ≤ t) (hm : 0 < m) :
    Integrable (fun w => max (m+Y t w) 0) μ ∧
    m ≤ ∫ w, max (m+Y t w) 0 ∂μ ∧ ∫ w, max (m+Y t w) 0 ∂μ ≤ m+s/(4*m) := by
  obtain ⟨i1,e1⟩ := process_mean hY hs ht
  obtain ⟨i2,e2⟩ := process_square hY hs ht
  have i3 : Integrable (fun w => m+Y t w) μ := (integrable_const m).add i1
  have i4 : Integrable (fun w => max (m+Y t w) 0) μ := i3.sup (integrable_const 0)
  have e3 : ∫ w, m+Y t w ∂μ = m := by
    rw [integral_add (integrable_const m) i1,e1]
    simp
  refine ⟨i4,?_,?_⟩
  · calc m = ∫ w, m+Y t w ∂μ := e3.symm
      _ ≤ _ := integral_mono i3 i4 fun w => le_max_left _ _
  · have i5 : Integrable (fun w => (m+Y t w)+(Y t w)^2/(4*m)) μ := i3.add (i2.div_const _)
    calc _ ≤ ∫ w, (m+Y t w)+(Y t w)^2/(4*m) ∂μ := by
          apply integral_mono i4 i5
          intro w
          have h1 : 0 ≤ (Y t w)^2/(4*m) := by positivity
          apply max_le (by linarith)
          have h2 : (m+Y t w)+(Y t w)^2/(4*m) = (2*m+Y t w)^2/(4*m) := by field_simp; ring
          change 0 ≤ (m+Y t w)+(Y t w)^2/(4*m)
          rw [h2]
          positivity
      _ = m+(s-variance s t)/(4*m) := by
          rw [integral_add i3 (i2.div_const _),e3,integral_div,e2]
      _ ≤ _ := by
          have := variance_pos hs ht
          have : (s-variance s t)/(4*m) ≤ s/(4*m) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith

/-- Dynamic investment differs from investment at the common limit only on early stops,
where it is zero. -/
theorem dynamic_investment_bound (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) {m : ℝ} (hm : 0 < m) :
    let τ := firstContact a s m Y
    let p := 2*Phi (-(m/Real.sqrt (s-2*a)))
    |∫ w, exposureAt (variance s (τ w)) (m+Y (τ w) w) ∂μ-
      ∫ w, exposureAt (variance s (limitQ s a)) (m+Y (limitQ s a) w) ∂μ| ≤
      (2*m*p+s/m)/(2*a) := by
  intro τ p
  obtain ⟨hQ,_,hvQ⟩ := limitQ_active hs ha hsa
  let Q := limitQ s a
  let A := {w | τ w < Q}
  have hA : MeasurableSet A :=
    measurableSet_lt (firstContact_rule hY hs ha m).measurable measurable_const
  have hpA : μ.real A ≤ p := early_stop_probability hY hs ha hsa m
  obtain ⟨i2,e2⟩ := process_square hY hs hQ.le
  have iQ : Integrable (fun w => exposureAt (variance s Q) (m+Y Q w)) μ :=
    (positive_mean_bounds hY hs hQ.le hm).1.div_const _
  have heq : (fun w => exposureAt (variance s (τ w)) (m+Y (τ w) w)) =
      Aᶜ.indicator (fun w => exposureAt (variance s Q) (m+Y Q w)) := by
    funext w
    by_cases hw : w ∈ A
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hw)]
      have h1 := early_contact_low hs ha m (hY.paths w) hw
      simp only [exposureAt]
      rw [max_eq_right h1.le,zero_div]
    · rw [indicator_of_mem hw]
      have h1 : τ w = Q := le_antisymm (firstContact_bounds hs ha m (hY.paths w)).2 (not_lt.mp hw)
      rw [h1]
  have hdiff : ∫ w, exposureAt (variance s (τ w)) (m+Y (τ w) w) ∂μ-
      ∫ w, exposureAt (variance s Q) (m+Y Q w) ∂μ =
      -∫ w in A, exposureAt (variance s Q) (m+Y Q w) ∂μ := by
    rw [heq,integral_indicator hA.compl,← integral_add_compl hA iQ]
    ring
  rw [hdiff,abs_neg,abs_of_nonneg]
  · have i5 : Integrable (fun w => (2*m+(Y Q w)^2/m)/(2*a)) μ :=
      ((integrable_const (2*m)).add (i2.div_const m)).div_const _
    have hle : ∫ w in A, exposureAt (variance s Q) (m+Y Q w) ∂μ ≤
        ∫ w in A, (2*m+(Y Q w)^2/m)/(2*a) ∂μ := by
      apply integral_mono iQ.integrableOn i5.integrableOn
      intro w
      simp only [exposureAt]
      rw [hvQ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h2 : 0 ≤ (Y Q w)^2/m := by positivity
      apply max_le _ (by positivity)
      have h3 : 2*m+(Y Q w)^2/m-(m+Y Q w) = ((Y Q w-m/2)^2+3*m^2/4)/m := by field_simp; ring
      have h4 : 0 ≤ ((Y Q w-m/2)^2+3*m^2/4)/m := by positivity
      linarith
    refine hle.trans ?_
    rw [integral_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [integral_add (integrable_const (2*m)).integrableOn (i2.div_const m).integrableOn]
    apply add_le_add
    · rw [setIntegral_const,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hpA (by positivity)
    · calc _ ≤ ∫ w, (Y Q w)^2/m ∂μ :=
            setIntegral_le_integral (i2.div_const m)
              (Eventually.of_forall fun w => by positivity)
        _ = (s-variance s Q)/m := by rw [integral_div,e2]
        _ ≤ _ := div_le_div_of_nonneg_right (by have := variance_pos hs hQ.le; linarith) hm.le
  · apply integral_nonneg
    intro w
    have := variance_pos hs hQ.le
    exact div_nonneg (le_max_right _ _) this.le

end

namespace ProcessFamily
variable {s : ℝ} (P : ProcessFamily s)

open Classical in
/-- Expected dynamic investment in units of 1/γ, including the entry decision. -/
def meanInvestment (a b m : ℝ) : ℝ :=
  ∫ w, exposureAt (variance s (dynQuantity a b s m (P.Y m) w))
    (m+P.Y m (dynQuantity a b s m (P.Y m) w) w) ∂P.μ m

/-- Expected investment after a fixed quantity. -/
def fixedInvestment (q m : ℝ) : ℝ := ∫ w, exposureAt (variance s q) (m+P.Y m q w) ∂P.μ m

theorem no_entry_investment {a b m : ℝ} (h : ¬ Enters a b s m) :
    P.meanInvestment a b m = P.fixedInvestment 0 m := by
  simp only [meanInvestment,fixedInvestment,dynQuantity,if_neg h]

/-- Corollary 6. Dividing by γ gives investment in the units of the paper. -/
theorem investment_gap_limits {a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    {q : ℝ → ℝ} (hq : ∀ m, chosen s m a b (q m)) :
    Tendsto (fun m => P.meanInvestment a b m-P.fixedInvestment (q m) m) atTop (𝓝 0) ∧
    Tendsto (fun m => P.meanInvestment a b m-P.fixedInvestment (q m) m) atBot (𝓝 0) := by
  have hzero (m : ℝ) (h : ¬ Enters a b s m) :
      P.meanInvestment a b m-P.fixedInvestment (q m) m = 0 := by
    have h1 : q m = 0 := by
      rcases (hq m).1.eq_or_lt with h0 | h0
      · exact h0.symm
      · exact absurd (static_implies_entry hs h0 (hq m)) h
    rw [h1,P.no_entry_investment h,sub_self]
  constructor
  · rcases le_or_gt s (2*a) with h | hsa
    · exact tendsto_const_nhds.congr fun m => (hzero m (no_entry_high_cost hs hb h m)).symm
    rcases le_or_gt (entryValue s a) b with h1 | h1
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
      exact (hzero m (no_entry_high_fee hs ha hsa hm h1)).symm
    obtain ⟨hQ,_,hvQ⟩ := limitQ_active hs ha hsa
    obtain ⟨_,hpos,hgap⟩ := (static_high_limit hs ha hsa hq).1 h1
    have hσ : 0 < Real.sqrt (s-2*a) := Real.sqrt_pos.mpr (by linarith)
    let σ := Real.sqrt (s-2*a)
    -- the bound tends to zero
    have hs1 : Tendsto (fun m : ℝ => s/m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hs2 : Tendsto (fun m : ℝ => 2*m*(2*Phi (-(m/σ)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℝ => 4*σ^3*(1/m)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ)).div_atTop tendsto_id).const_mul (4*σ^3)
      apply squeeze_zero' _ _ h2
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
        have := (Phi_pos (-(m/σ))).le
        positivity
      · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm1
        have hm : 0 < m := by linarith
        have hx : 0 < m/σ := div_pos hm hσ
        have h3 := (mills hx).le
        have h4 := sq_mul_phi_le (m/σ)
        have h5 : (m/σ)^2*((m/σ)*Phi (-(m/σ))) ≤ 1 :=
          (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h4
        have h6 : m^3*Phi (-(m/σ)) ≤ σ^3 := by
          have e : (m/σ)^2*((m/σ)*Phi (-(m/σ))) = m^3*Phi (-(m/σ))/σ^3 := by
            have := hσ.ne'
            field_simp
          rw [e,div_le_one (pow_pos hσ 3)] at h5
          exact h5
        have h7 : m*Phi (-(m/σ)) ≤ σ^3*(1/m) := by
          rw [mul_one_div,le_div_iff₀ hm]
          have h8 := (Phi_pos (-(m/σ))).le
          have h9 : m*Phi (-(m/σ))*m ≤ m^3*Phi (-(m/σ)) := by
            have h10 : m^2 ≤ m^3 := pow_le_pow_right₀ hm1 (by norm_num)
            have := mul_le_mul_of_nonneg_right h10 h8
            linarith
          linarith
        linarith
    have hbound : Tendsto (fun m : ℝ => (2*m*(2*Phi (-(m/σ)))+s/m)/(2*a)+
        (m*(limitQ s a-q m)+s/m/4*(1/s+limitQ s a))) atTop (𝓝 0) := by
      have h2 := ((hs2.add hs1).div_const (2*a)).add
        (hgap.add ((hs1.div_const 4).mul_const (1/s+limitQ s a)))
      simpa using h2
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hpos,eventually_gt_atTop (0:ℝ),high_prior_entry hs ha hsa h1]
      with m hqm hm hen
    have hq0 := (hq m).1
    have hqQ : q m ≤ limitQ s a := by
      rw [(limitQ_active hs ha hsa).2.1]
      exact (active_distance hs ha hqm (hq m)).1.le
    have hA := dynamic_investment_bound (P.learn m) hs ha hsa hm
    have hdyn : P.meanInvestment a b m =
        ∫ w, exposureAt (variance s (firstContact a s m (P.Y m) w))
          (m+P.Y m (firstContact a s m (P.Y m) w) w) ∂P.μ m := by
      simp only [meanInvestment,dynQuantity,if_pos hen]
    simp only at hA
    rw [← hdyn] at hA
    have hfix (t : ℝ) (ht : 0 ≤ t) : P.fixedInvestment t m =
        (∫ w, max (m+P.Y m t w) 0 ∂P.μ m)*(1/s+t) := by
      unfold fixedInvestment exposureAt
      rw [integral_div,← precision hs ht]
      ring
    change |P.meanInvestment a b m-P.fixedInvestment (limitQ s a) m| ≤ _ at hA
    obtain ⟨_,l1,u1⟩ := positive_mean_bounds (P.learn m) hs hQ.le hm
    obtain ⟨_,l2,u2⟩ := positive_mean_bounds (P.learn m) hs hq0 hm
    have hB : |P.fixedInvestment (limitQ s a) m-P.fixedInvestment (q m) m| ≤
        m*(limitQ s a-q m)+s/m/4*(1/s+limitQ s a) := by
      rw [hfix _ hQ.le,hfix _ hq0]
      have p1 : 0 < 1/s+limitQ s a := by positivity
      have p2 : 0 < 1/s+q m := by positivity
      have e : s/(4*m) = s/m/4 := by field_simp
      rw [e] at u1 u2
      have k1 := mul_le_mul_of_nonneg_right l1 p1.le
      have k2 := mul_le_mul_of_nonneg_right u1 p1.le
      have k3 := mul_le_mul_of_nonneg_right l2 p2.le
      have k4 := mul_le_mul_of_nonneg_right u2 p2.le
      have k5 : 0 ≤ s/m/4 := by positivity
      have k6 := mul_le_mul_of_nonneg_left hqQ k5
      have k7 := mul_le_mul_of_nonneg_left hqQ hm.le
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs]
    calc _ = |(P.meanInvestment a b m-P.fixedInvestment (limitQ s a) m)+
          (P.fixedInvestment (limitQ s a) m-P.fixedInvestment (q m) m)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hA hB)
  · apply tendsto_const_nhds.congr'
    filter_upwards [both_zero_low hs ha hb hq] with m hm
    exact (hzero m hm.1).symm

end ProcessFamily

end IA
