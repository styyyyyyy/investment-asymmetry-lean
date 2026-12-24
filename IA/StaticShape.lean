import IA.GaussianTail

/-! Corollaries 1 and 2, Lemma 5, Proposition 2 and the related appendix
results, stated for the actual Gaussian objective. The gain is
v(q) = E·(H(0) - exp(b+aq)·H(q)) for q > 0 and v(0) = 0, with E = exp(-γRκ),
a = γRc and b = γRF. -/
noncomputable section
open Set Filter Topology
namespace IA

/-- Value of information in expected utility. -/
def infoValue (E s m a b q : ℝ) : ℝ := E*(avgLoss s m 0 - totalLoss s m a b q)

theorem infoValue_zero (E s m a b : ℝ) : infoValue E s m a b 0 = 0 := by
  simp [infoValue,totalLoss]

theorem infoValue_pos {E q : ℝ} (hE : 0 < E) (hq : 0 < q) (s m a b : ℝ) :
    0 < infoValue E s m a b q ↔ Real.exp (b+a*q)*avgLoss s m q < avgLoss s m 0 := by
  unfold infoValue totalLoss paidLoss
  rw [if_neg hq.ne', mul_pos_iff_of_pos_left hE, sub_pos]

theorem infoValue_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (E m a b : ℝ) :
    HasDerivAt (infoValue E s m a b) (-(E*Real.exp b*waitSlope s m a q)) q := by
  have h := ((wait_deriv hs hq m a).const_mul (Real.exp b)).const_sub (avgLoss s m 0)
  have h2 := h.const_mul E
  have h3 : HasDerivAt (infoValue E s m a b) (E*-(Real.exp b*waitSlope s m a q)) q := by
    apply h2.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    simp only [infoValue,totalLoss,if_neg hx',paidLoss,waitLoss,Real.exp_add]
    ring
  convert h3 using 1
  ring

/-- Corollary 1. All three right limits of the marginal value at zero. -/
theorem marginal_right_limit {s : ℝ} (hs : 0 < s) (E m a b : ℝ) :
    Tendsto (deriv (infoValue E s m a b)) (𝓝[>] 0)
      (𝓝 (E*Real.exp b*(if 0 < m then weight s m*(s-2*a)/2 else
        if m = 0 then (s-4*a)/4 else -a))) := by
  have h := (slope_right_cases hs m a).const_mul (-(E*Real.exp b))
  have he : -(E*Real.exp b)*(a*avgLoss s m 0 - s*
      (if 0 < m then weight s m else if m = 0 then 1/2 else 0)/2) =
      E*Real.exp b*(if 0 < m then weight s m*(s-2*a)/2 else
        if m = 0 then (s-4*a)/4 else -a) := by
    rw [avgLoss_zero]
    split_ifs with h1 h2
    · rw [max_eq_left h1.le]
      have : Real.exp (-(m^2/(2*s))) = weight s m := by unfold weight; rw [neg_div]
      rw [this]
      ring
    · subst h2
      simp
      ring
    · rw [max_eq_right (not_lt.mp h1)]
      simp
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [(infoValue_deriv hs hq E m a b).deriv]
  ring

/-- Corollary OA.1. The fixed fee causes a downward jump at zero. -/
theorem value_near_zero {s : ℝ} (hs : 0 < s) (E m a b : ℝ) :
    Tendsto (infoValue E s m a b) (𝓝[>] 0)
      (𝓝 (-(E*(Real.exp b-1)*avgLoss s m 0))) := by
  have hc : Continuous (fun q => E*(avgLoss s m 0-Real.exp (b+a*q)*avgLoss s m q)) := by
    have := avgLoss_continuous hs m
    fun_prop
  have h := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have he : E*(avgLoss s m 0-Real.exp (b+a*0)*avgLoss s m 0) =
      -(E*(Real.exp b-1)*avgLoss s m 0) := by simp; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 0 := ne_of_gt hq
  simp [infoValue,totalLoss,paidLoss,hq']

/-- The three fixed-cost conditions of Corollary 2 in one formula. -/
def fullInfo (s m b : ℝ) : Prop :=
  b < -Real.log (Phi (-(m/Real.sqrt s))) - (max m 0)^2/(2*s)

theorem fullInfo_iff (s m b : ℝ) :
    fullInfo s m b ↔ Real.exp b*Phi (-(m/Real.sqrt s)) < avgLoss s m 0 := by
  have hp := Phi_pos (-(m/Real.sqrt s))
  rw [avgLoss_zero]
  have h : Real.exp b*Phi (-(m/Real.sqrt s)) =
      Real.exp (b+Real.log (Phi (-(m/Real.sqrt s)))) := by
    rw [Real.exp_add,Real.exp_log hp]
  rw [h,Real.exp_lt_exp]
  unfold fullInfo
  constructor <;> intro h <;> linarith

/-- The printed cases of Corollary 2 at the prior threshold. -/
theorem fullInfo_threshold (s b : ℝ) : fullInfo s 0 b ↔ b < Real.log 2 := by
  unfold fullInfo
  have h : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  simp only [zero_div,neg_zero,Phi_zero,h,max_self]
  norm_num

/-- Corollary 2 and Corollary OA.2. With no marginal cost, more information is always
better among positive quantities, no finite quantity is optimal, and the
full-information limit beats no information exactly under the stated condition. -/
theorem full_information {E s : ℝ} (hE : 0 < E) (hs : 0 < s) (m b : ℝ) :
    StrictMonoOn (infoValue E s m 0 b) (Ioi 0) ∧
    Tendsto (infoValue E s m 0 b) atTop
      (𝓝 (E*(avgLoss s m 0-Real.exp b*Phi (-(m/Real.sqrt s))))) ∧
    (0 < E*(avgLoss s m 0-Real.exp b*Phi (-(m/Real.sqrt s))) ↔ fullInfo s m b) ∧
    (fullInfo s m b → ∀ q : ℝ, 0 ≤ q → ∃ t : ℝ, q < t ∧
      infoValue E s m 0 b q < infoValue E s m 0 b t) := by
  have hmono : StrictMonoOn (infoValue E s m 0 b) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : x ≠ 0 := ne_of_gt hx
    have hy' : y ≠ 0 := ne_of_gt hy
    have h := avgLoss_strictAnti hs m (mem_Ici.mpr (le_of_lt hx)) (mem_Ici.mpr (le_of_lt hy)) hxy
    have h2 := mul_lt_mul_of_pos_left h (Real.exp_pos b)
    simp only [infoValue,totalLoss,if_neg hx',if_neg hy',paidLoss,zero_mul,add_zero]
    exact mul_lt_mul_of_pos_left (by linarith) hE
  have hlim : Tendsto (infoValue E s m 0 b) atTop
      (𝓝 (E*(avgLoss s m 0-Real.exp b*Phi (-(m/Real.sqrt s))))) := by
    have h := (((avgLoss_top hs m).const_mul (Real.exp b)).const_sub (avgLoss s m 0)).const_mul E
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    simp [infoValue,totalLoss,paidLoss,hq.ne']
  have hiff : 0 < E*(avgLoss s m 0-Real.exp b*Phi (-(m/Real.sqrt s))) ↔ fullInfo s m b := by
    rw [mul_pos_iff_of_pos_left hE,sub_pos,fullInfo_iff]
  refine ⟨hmono,hlim,hiff,?_⟩
  intro hf q hq
  rcases hq.eq_or_lt with h | h
  · subst h
    rw [infoValue_zero]
    obtain ⟨t,ht,ht'⟩ := ((hlim.eventually (Ioi_mem_nhds (hiff.mpr hf))).and
      (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨t,ht',ht⟩
  · exact ⟨q+1,by linarith,hmono h (show 0 < q+1 by linarith) (by linarith)⟩

/-- Gross gain in log units. -/
def logGain (s m q : ℝ) : ℝ := Real.log (avgLoss s m 0) - Real.log (avgLoss s m q)

theorem avgLoss_pos' {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m : ℝ) : 0 < avgLoss s m q :=
  (Phi_pos _).trans (avgLoss_above_limit hs hq m)

theorem logGain_iff {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m d : ℝ) :
    d < logGain s m q ↔ Real.exp d*avgLoss s m q < avgLoss s m 0 := by
  have h1 := avgLoss_pos' hs hq m
  have h0 := avgLoss_pos' hs le_rfl m
  rw [logGain,← Real.log_lt_log_iff (mul_pos (Real.exp_pos d) h1) h0,
    Real.log_mul (Real.exp_pos d).ne' h1.ne',Real.log_exp,lt_sub_iff_add_lt]

theorem logGain_le_iff {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m d : ℝ) :
    logGain s m q ≤ d ↔ avgLoss s m 0 ≤ Real.exp d*avgLoss s m q := by
  rw [← not_lt,← not_lt,logGain_iff hs hq]

theorem logGain_bound {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (m : ℝ) :
    logGain s m q ≤ s/2*q := by
  rw [logGain_le_iff hs hq]
  have h := wait_after_cut hs (show s ≤ 2*(s/2) by linarith) m
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq) hq
  simpa [waitLoss] using h

/-- For priors at or below the threshold the gain per unit is half as large. -/
theorem logGain_bound_low {s q m : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (hm : m ≤ 0) :
    logGain s m q ≤ s/4*q := by
  rw [logGain_le_iff hs hq]
  have h0 : avgLoss s m 0 = 1 := by simp [avgLoss_zero,max_eq_right hm]
  rw [h0]
  have h1 := avgLoss_antitone_mean (q := q) hs hm
  have h2 : 1 ≤ Real.exp (s/4*q)*avgLoss s 0 q := by
    rw [avgLoss_threshold hs hq]
    have hr : 0 < rootA s q := by unfold rootA; positivity
    have hr2 : (rootA s q)^2 = 1+s*q := Real.sq_sqrt (by positivity)
    have he : rootA s q ≤ (Real.exp (s/4*q))^2 := by
      rw [← Real.exp_nat_mul]
      have h3 : rootA s q ≤ 1+s*q/2 := by nlinarith [sq_nonneg (rootA s q-1)]
      have h4 := Real.add_one_le_exp ((2:ℕ)*(s/4*q))
      push_cast at h4 ⊢
      linarith
    have hx := Real.exp_pos (s/4*q)
    have h5 : 2*rootA s q ≤ Real.exp (s/4*q)*(rootA s q+1) := by
      nlinarith [sq_nonneg (Real.exp (s/4*q)-1),
        sq_nonneg (rootA s q-Real.exp (s/4*q)),mul_pos hx hr,
        mul_nonneg (sub_nonneg.mpr he) (Real.add_one_le_exp (s/4*q) |> fun h =>
          (by nlinarith [mul_nonneg hs.le hq] : (0:ℝ) ≤ Real.exp (s/4*q)-1))]
    have h6 : Real.exp (s/4*q)*((1+1/rootA s q)/2) =
        Real.exp (s/4*q)*(rootA s q+1)/(2*rootA s q) := by field_simp
    rw [h6,le_div_iff₀ (by positivity)]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

/-- The choke-off marginal cost, in units a = γRc. -/
def chokeCost (s m b : ℝ) : ℝ := sSup ((fun q => (logGain s m q-b)/q) '' Ioi 0)

theorem choke_bdd {s b B : ℝ} (hb : 0 ≤ b) (m : ℝ)
    (h : ∀ q : ℝ, 0 < q → logGain s m q ≤ B*q) :
    B ∈ upperBounds ((fun q => (logGain s m q-b)/q) '' Ioi 0) := by
  rintro _ ⟨q,hq,rfl⟩
  have hq' : 0 < q := hq
  exact (div_le_iff₀ hq').mpr (by linarith [h q hq'])

/-- Lemma 5, defining property: below the choke-off cost some quantity has
strictly positive value, and above or at it none does. -/
theorem choke_iff {E s b : ℝ} (hE : 0 < E) (hs : 0 < s) (hb : 0 ≤ b) (m a : ℝ) :
    a < chokeCost s m b ↔ ∃ q : ℝ, 0 < q ∧ 0 < infoValue E s m a b q := by
  have hB := choke_bdd hb m (fun q hq => logGain_bound hs (le_of_lt hq) m)
  unfold chokeCost
  rw [choke ⟨_,hB⟩]
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(infoValue_pos hE hq s m a b).mpr ((logGain_iff hs hq.le m _).mp h)⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(logGain_iff hs hq.le m _).mpr ((infoValue_pos hE hq s m a b).mp h)⟩

theorem choke_nonempty (s m b : ℝ) : ((fun q => (logGain s m q-b)/q) '' Ioi 0).Nonempty :=
  ⟨_,1,mem_Ioi.mpr one_pos,rfl⟩

theorem choke_upper {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (m : ℝ) : chokeCost s m b ≤ s/2 :=
  csSup_le (choke_nonempty s m b) (choke_bdd hb m (fun _ hq => logGain_bound hs hq.le m))

theorem choke_upper_low {s b m : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hm : m ≤ 0) :
    chokeCost s m b ≤ s/4 :=
  csSup_le (choke_nonempty s m b) (choke_bdd hb m (fun _ hq => logGain_bound_low hs hq.le hm))

theorem choke_positive {s b m : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (h : fullInfo s m b) :
    0 < chokeCost s m b := by
  rw [choke_iff one_pos hs hb]
  obtain ⟨_,_,_,h4⟩ := full_information one_pos hs m b
  obtain ⟨t,ht,hv⟩ := h4 h 0 le_rfl
  rw [infoValue_zero] at hv
  exact ⟨t,ht,hv⟩

/-- A negative right slope of the waiting loss makes small quantities profitable. -/
theorem gain_from_slope {s m a l : ℝ} (hs : 0 < s)
    (hl : Tendsto (waitSlope s m a) (𝓝[>] 0) (𝓝 l)) (h : l < 0) :
    ∃ t : ℝ, 0 < t ∧ waitLoss s m a t < waitLoss s m a 0 := by
  have hneg : {x | waitSlope s m a x < 0} ∈ 𝓝[>] (0:ℝ) := hl.eventually (Iio_mem_nhds h)
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hδ' : 0 < δ := hδ
  have ht : 0 < δ/2 := by linarith
  have hanti : StrictAntiOn (waitLoss s m a) (Icc 0 (δ/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (δ/2)) (wait_cont hs m a).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(wait_deriv hs hx.1 m a).deriv]
    exact hd ⟨hx.1,by linarith [hx.2]⟩
  exact ⟨δ/2,ht,hanti ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht⟩

theorem choke_from_wait {s m a : ℝ} (hs : 0 < s)
    (h : ∃ t : ℝ, 0 < t ∧ waitLoss s m a t < waitLoss s m a 0) : a < chokeCost s m 0 := by
  rw [choke_iff one_pos hs le_rfl]
  obtain ⟨t,ht,hw⟩ := h
  refine ⟨t,ht,(infoValue_pos one_pos ht s m a 0).mpr ?_⟩
  simpa [waitLoss] using hw

/-- Lemma 5 with F = 0: exact choke-off costs. -/
theorem choke_no_fee_high {s m : ℝ} (hs : 0 < s) (hm : 0 < m) : chokeCost s m 0 = s/2 := by
  apply le_antisymm (choke_upper hs le_rfl m)
  apply le_of_forall_lt
  intro a ha
  apply choke_from_wait hs
  obtain ⟨t,ht,_,h⟩ := wait_before_cut hs (show 2*a < s by linarith) hm 1 one_pos
  exact ⟨t,ht,h⟩

theorem choke_no_fee_threshold {s : ℝ} (hs : 0 < s) : chokeCost s 0 0 = s/4 := by
  apply le_antisymm (choke_upper_low hs le_rfl le_rfl)
  apply le_of_forall_lt
  intro a ha
  apply choke_from_wait hs
  apply gain_from_slope hs (slope_right_cases hs 0 a)
  simp [avgLoss_zero]
  linarith

/-- Lemma 5. The bounds in every case. For an unfavorable prior the bound is
s/4, stronger than the strict bound s/2 printed in the paper. -/
theorem choke_off_cost {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (m : ℝ) (h : fullInfo s m b) :
    (m < 0 → 0 < chokeCost s m b ∧ chokeCost s m b < s/2) ∧
    (0 < m → 0 < chokeCost s m b ∧ chokeCost s m b ≤ s/2) ∧
    (m = 0 → 0 < chokeCost s m b ∧ chokeCost s m b ≤ s/4) ∧
    (b = 0 → 0 < m → chokeCost s m b = s/2) ∧
    (b = 0 → m = 0 → chokeCost s m b = s/4) := by
  have hp := choke_positive hs hb h
  refine ⟨fun hm => ⟨hp,?_⟩,fun _ => ⟨hp,choke_upper hs hb m⟩,
    fun hm => ⟨hp,choke_upper_low hs hb hm.le⟩,?_,?_⟩
  · linarith [choke_upper_low hs hb hm.le]
  · rintro rfl hm
    exact choke_no_fee_high hs hm
  · rintro rfl rfl
    exact choke_no_fee_threshold hs

/-- Corollary 4. Small positive quantities are strictly worse than none. -/
theorem lumpiness {E s a b m : ℝ} (hE : 0 < E) (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (h : 0 < b ∨ m < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 0 < q → q < ε → infoValue E s m a b q < 0 := by
  have key : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 0 < q → q < ε →
      totalLoss s m a b 0 < totalLoss s m a b q := by
    rcases hb.eq_or_lt with h0 | h0
    · subst h0
      exact adverse_exclusion hs (h.resolve_left (lt_irrefl 0)) ha
    · exact fee_exclusion hs h0 m a
  obtain ⟨ε,hε,h1⟩ := key
  refine ⟨ε,hε,fun q hq hq' => ?_⟩
  have h2 := h1 q hq hq'
  have h3 : totalLoss s m a b 0 = avgLoss s m 0 := by simp [totalLoss]
  rw [h3] at h2
  exact mul_neg_of_pos_of_neg hE (by linarith)

theorem infoValue_deriv_order {E s m a : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : 0 ≤ m) (b : ℝ) :
    StrictAntiOn (deriv (infoValue E s m a b)) (Ioi 0) := by
  have h := slope_order (D := fun x => b+a*x) (L := fun _ => a) hs hm
    (fun t _ => linear_cost_deriv a b t) (fun t _ => ⟨0,hasDerivAt_const t a,le_rfl⟩)
  intro x hx y hy hxy
  rw [(infoValue_deriv hs hx E m a b).deriv,(infoValue_deriv hs hy E m a b).deriv]
  have key (q : ℝ) (hq : 0 < q) :
      -(E*Real.exp b*waitSlope s m a q) = E*slope s m (fun x => b+a*x) (fun _ => a) q := by
    unfold waitSlope slope
    rw [avgLoss_closed hs hq m,Real.exp_add]
    ring
  rw [key x hx,key y hy]
  exact mul_lt_mul_of_pos_left (h hx hy hxy) hE

/-- Proposition 2(i). -/
theorem value_concave_positive {E s m a : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : 0 ≤ m) (b : ℝ) :
    StrictConcaveOn ℝ (Ioi 0) (infoValue E s m a b) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
  · exact fun x hx => (infoValue_deriv hs hx E m a b).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact infoValue_deriv_order hE hs hm b

theorem infoValue_no_fee (E s m a : ℝ) :
    infoValue E s m a 0 = fun q => E*(avgLoss s m 0-waitLoss s m a q) := by
  funext q
  by_cases h : q = 0
  · subst h
    simp [infoValue,totalLoss,waitLoss]
  · simp [infoValue,totalLoss,paidLoss,waitLoss,h]

/-- Proposition 2(ii). -/
theorem value_concave_no_fee {E s m a : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : 0 ≤ m) :
    StrictConcaveOn ℝ (Ici 0) (infoValue E s m a 0) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
  · rw [infoValue_no_fee]
    exact (continuous_const.mul (continuous_const.sub (wait_cont hs m a))).continuousOn
  · rw [interior_Ici]
    exact infoValue_deriv_order hE hs hm 0

/-- Proposition 2(iii). -/
theorem value_not_concave {E s m a b : ℝ} (hE : 0 < E) (hs : 0 < s) (hm : m < 0)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : a < chokeCost s m b) :
    ¬ ConcaveOn ℝ (Ici 0) (infoValue E s m a b) := by
  intro hcon
  obtain ⟨q,hq,hv⟩ := (choke_iff hE hs hb m a).mp hc
  obtain ⟨ε,hε,hneg⟩ := lumpiness hE hs ha hb (Or.inr hm)
  let t := min (1/2) (ε/(2*q))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h := hcon.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hq.le)
    (show 0 ≤ 1-t by linarith) ht.le (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,infoValue_zero] at h
  have hs' : t*q < ε := by
    have h1 : t*q ≤ ε/(2*q)*q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le
    have h2 : ε/(2*q)*q = ε/2 := by field_simp
    linarith
  linarith [hneg (t*q) (mul_pos ht hq) hs',mul_pos ht hv]

end IA
