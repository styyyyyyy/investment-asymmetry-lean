import IA.Filtering
import IA.HighBelief

/-! The stopping quantity as the first contact of value and exercise payoff,
its measurability, and comparative statics along a path. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-- The information limit. -/
def limitQ (s a : ℝ) : ℝ := horizon s a

theorem limitQ_nonneg (s a : ℝ) : 0 ≤ limitQ s a := le_max_right _ _

theorem limitQ_variance {s a : ℝ} (hs : 0 < s) (ha : 0 < a) : variance s (limitQ s a) ≤ 2*a := by
  by_contra! h
  exact lt_irrefl _ ((before_horizon hs ha (limitQ_nonneg s a)).mpr h)

theorem limitQ_active {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (h : 2*a < s) :
    0 < limitQ s a ∧ limitQ s a = 1/(2*a)-1/s ∧ variance s (limitQ s a) = 2*a := by
  have hT : 0 < 1/(2*a)-1/s := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) h)
  have he : limitQ s a = 1/(2*a)-1/s := max_eq_left hT.le
  refine ⟨by rw [he]; exact hT,he,?_⟩
  have h1 := precision hs (limitQ_nonneg s a)
  rw [he] at h1 ⊢
  have h2 : 1/variance s (1/(2*a)-1/s) = 1/(2*a) := by rw [h1]; ring
  have h3 := variance_pos hs hT.le
  rw [div_eq_div_iff h3.ne' (by positivity)] at h2
  linarith

def Contact (a v m : ℝ) : Prop := minLoss a v m = ell v m

theorem contact_iff {a v m : ℝ} (hv : 0 < v) :
    Contact a v m ↔ ((v,m) : ℝ × ℝ) ∉
      {p : ℝ × ℝ | 0 < p.1 ∧ minLoss a p.1 p.2 < ell p.1 p.2} := by
  simp only [Contact,mem_setOf_eq,not_and,not_lt]
  constructor
  · exact fun h _ => h.ge
  · exact fun h => le_antisymm (minLoss_le_ell hv a m) (h hv)

/-- Theorem 3 at a state: more expensive information enlarges the stopping region. -/
theorem contact_cost {a c v m : ℝ} (hv : 0 < v) (hac : a ≤ c) (h : Contact a v m) :
    Contact c v m := by
  apply le_antisymm (minLoss_le_ell hv c m)
  have h1 := minLoss_cost hv hac m
  rwa [show minLoss a v m = ell v m from h] at h1

section
variable {Ω : Type*} {Y : ℝ → Ω → ℝ}

def contactTimes (a s m : ℝ) (Y : ℝ → Ω → ℝ) (w : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ Contact a (variance s t) (m+Y t w)}

/-- The stopping quantity after entry. -/
def firstContact (a s m : ℝ) (Y : ℝ → Ω → ℝ) (w : Ω) : ℝ := sInf (contactTimes a s m Y w)

theorem state_continuous {s : ℝ} (hs : 0 < s) (m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) :
    Continuous (fun t : ℝ => ((variance s (max t 0),m+Y (max t 0) w) : ℝ × ℝ)) := by
  have h1 : Continuous (fun t : ℝ => variance s (max t 0)) := by
    unfold variance
    apply continuous_const.div (by fun_prop)
    intro t
    have := le_max_right t (0:ℝ)
    positivity
  exact h1.prodMk (continuous_const.add (hY.comp (by fun_prop)))

theorem contactTimes_closed {s : ℝ} (hs : 0 < s) (a m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) : IsClosed (contactTimes a s m Y w) := by
  have he : contactTimes a s m Y w = Ici 0 ∩
      (fun t : ℝ => ((variance s (max t 0),m+Y (max t 0) w) : ℝ × ℝ)) ⁻¹'
        {p : ℝ × ℝ | 0 < p.1 ∧ minLoss a p.1 p.2 < ell p.1 p.2}ᶜ := by
    ext t
    simp only [contactTimes,mem_setOf_eq,mem_inter_iff,mem_Ici,mem_preimage]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      rw [max_eq_left h1]
      exact (contact_iff (variance_pos hs h1)).mp h2
    · rintro ⟨h1,h2⟩
      rw [max_eq_left h1] at h2
      exact ⟨h1,(contact_iff (variance_pos hs h1)).mpr h2⟩
  rw [he]
  exact isClosed_Ici.inter ((continuation_open a).isClosed_compl.preimage (state_continuous hs m hY))

theorem limit_contact {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (m : ℝ) (Y : ℝ → Ω → ℝ) (w : Ω) :
    limitQ s a ∈ contactTimes a s m Y w :=
  ⟨limitQ_nonneg s a,stop_after_horizon (variance_pos hs (limitQ_nonneg s a))
    (limitQ_variance hs ha) _⟩

theorem firstContact_least {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) :
    IsLeast (contactTimes a s m Y w) (firstContact a s m Y w) :=
  (contactTimes_closed hs a m hY).isLeast_csInf ⟨_,limit_contact hs ha m Y w⟩
    ⟨0,fun _ h => h.1⟩

theorem firstContact_bounds {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) :
    0 ≤ firstContact a s m Y w ∧ firstContact a s m Y w ≤ limitQ s a :=
  ⟨(firstContact_least hs ha m hY).1.1,
    (firstContact_least hs ha m hY).2 (limit_contact hs ha m Y w)⟩

/-- Theorem 3(ii),(iii). Along the same signal path the stopping quantity falls with
a = γRc, hence with γ and with c. -/
theorem firstContact_cost {s a c : ℝ} (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c) (m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) :
    firstContact c s m Y w ≤ firstContact a s m Y w := by
  have h1 := (firstContact_least hs ha m hY).1
  exact (firstContact_least hs (ha.trans_le hac) m hY).2
    ⟨h1.1,contact_cost (variance_pos hs h1.1) hac h1.2⟩

/-- A stop before the information limit happens strictly below the threshold. -/
theorem early_contact_low {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (m : ℝ) {w : Ω}
    (hY : Continuous (fun t => Y t w)) (h : firstContact a s m Y w < limitQ s a) :
    m+Y (firstContact a s m Y w) w < 0 := by
  have h1 := (firstContact_least hs ha m hY).1
  by_contra! hn
  have hv := variance_pos hs h1.1
  have h2 := (before_horizon hs ha h1.1).mp h
  exact (((stopping_geometry hv ha).1 h2).1 _ hn).ne h1.2

end

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ℝ m₀} {s a : ℝ} {Y : ℝ → Ω → ℝ}

/-- First contact is a stopping time of the observation filtration. -/
theorem firstContact_rule (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ) :
    IsRule F (firstContact a s m Y) := by
  refine ⟨fun w => (firstContact_bounds hs ha m (hY.paths w)).1,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : {w | firstContact a s m Y w ≤ t} = ∅ := by
      ext w
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_le]
      exact ht.trans_le (firstContact_bounds hs ha m (hY.paths w)).1
    rw [he]
    exact @MeasurableSet.empty _ (F t)
  let G : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ minLoss a p.1 p.2 < ell p.1 p.2}
  have hG : IsOpen G := continuation_open a
  have hGne : (Gᶜ).Nonempty := ⟨(0,0),fun h => lt_irrefl _ h.1⟩
  let D := fun p : ℝ × ℝ => Metric.infDist p Gᶜ
  have hD : Continuous D := Metric.continuous_infDist_pt _
  have hDpos (p : ℝ × ℝ) : p ∈ G ↔ 0 < D p := by
    have := hG.isClosed_compl.notMem_iff_infDist_pos hGne (x := p)
    simpa using this
  let c := fun x : ℝ => min (max x 0) t
  have hc : Continuous c := by fun_prop
  have hc0 (x : ℝ) : 0 ≤ c x := le_min (le_max_right _ _) ht
  have hct (x : ℝ) : c x ≤ t := min_le_right _ _
  let P := fun (x : ℝ) (w : Ω) => ((variance s (c x),m+Y (c x) w) : ℝ × ℝ)
  have hP (w : Ω) : Continuous (fun x => P x w) := by
    have h1 := (state_continuous hs m (hY.paths w)).comp hc
    refine h1.congr fun x => ?_
    simp only [Function.comp_apply,P,max_eq_left (hc0 x)]
  have he : {w | firstContact a s m Y w ≤ t}ᶜ =
      ⋃ n : ℕ, ⋂ r : ℚ, {w | 1/((n:ℝ)+1) ≤ D (P r w)} := by
    ext w
    have hleast := firstContact_least hs ha m (hY.paths w)
    simp only [mem_compl_iff,mem_setOf_eq,mem_iUnion,mem_iInter,not_le]
    constructor
    · intro hw
      have hpos (x : ℝ) : 0 < D (P x w) := by
        rw [← hDpos]
        by_contra hn
        have h1 : c x ∈ contactTimes a s m Y w :=
          ⟨hc0 x,(contact_iff (variance_pos hs (hc0 x))).mpr hn⟩
        exact (hw.trans_le (hleast.2 h1)).not_ge (hct x)
      obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
        ((hD.comp (hP w)).continuousOn)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hpos y)
      refine ⟨n,fun r => hn.le.trans ?_⟩
      have h2 : c (c (r:ℝ)) = c r := by
        change min (max (c (r:ℝ)) 0) t = _
        rw [max_eq_left (hc0 _),min_eq_left (hct _)]
      have h3 : P (c r) w = P r w := by simp only [P,h2]
      have h4 : D (P y w) ≤ D (P (c r) w) := hy ⟨hc0 _,hct _⟩
      rwa [h3] at h4
    · rintro ⟨n,hn⟩
      by_contra! hle
      let τ := firstContact a s m Y w
      have h0 : 0 ≤ τ := hleast.1.1
      have hcτ : c τ = τ := by
        change min (max τ 0) t = τ
        rw [max_eq_left h0,min_eq_left hle]
      have h1 : 1/((n:ℝ)+1) ≤ D (P τ w) := by
        have hcl : IsClosed {x : ℝ | 1/((n:ℝ)+1) ≤ D (P x w)} :=
          isClosed_le continuous_const (hD.comp (hP w))
        exact Rat.denseRange_cast.induction_on (p := fun x : ℝ => 1/((n:ℝ)+1) ≤ D (P x w))
          τ hcl hn
      have h2 : 0 < D (P τ w) := lt_of_lt_of_le (by positivity) h1
      rw [← hDpos] at h2
      apply (contact_iff (variance_pos hs h0)).mp hleast.1.2
      simpa only [P,hcτ] using h2
  have hm : MeasurableSet[F t] {w | firstContact a s m Y w ≤ t}ᶜ := by
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iInter
    intro r
    have h1 : Measurable[F t] (P r) :=
      measurable_const.prodMk (measurable_const.add
        ((hY.adapted _ (hc0 r)).mono (F.mono (hct r)) le_rfl))
    exact measurableSet_le measurable_const (hD.measurable.comp h1)
  exact MeasurableSet.compl_iff.mp hm

/-! ### Probability of an early stop -/

theorem stdLaw_Iic (x : ℝ) : stdLaw.real (Iic x) = Phi x := by
  unfold stdLaw Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal]
  · rfl
  · exact (Phi_pos x).le

variable [IsProbabilityMeasure μ]

theorem process_cdf (hY : LearningProcess μ F s Y) (hs : 0 < s) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u < t) (x : ℝ) :
    μ.real {w | Y t w-Y u w ≤ x} = Phi (x/Real.sqrt (variance s u-variance s t)) := by
  have hm : Measurable (fun w => Y t w-Y u w) := (hY.measurable t).sub (hY.measurable u)
  have hd : 0 < variance s u-variance s t := by
    have h1 := increment_clock hs hu (sub_nonneg.mpr hut.le)
    rw [add_sub_cancel] at h1
    rw [h1]
    exact mul_pos (mul_pos (variance_pos hs hu) (variance_pos hs (hu.trans hut.le)))
      (sub_pos.mpr hut)
  have he : exposure (variance s u) (t-u) = Real.sqrt (variance s u-variance s t) := by
    unfold exposure
    rw [max_eq_left (sub_nonneg.mpr hut.le),update hs hu (sub_nonneg.mpr hut.le),add_sub_cancel]
  have hσ := Real.sqrt_pos.mpr hd
  have h1 : μ.real {w | Y t w-Y u w ≤ x} = (μ.map (fun w => Y t w-Y u w)).real (Iic x) := by
    rw [map_measureReal_apply hm measurableSet_Iic]
    rfl
  rw [h1,increment_law hY hs hu hut.le,map_measureReal_apply (by fun_prop) measurableSet_Iic,
    ← stdLaw_Iic,he]
  congr 1
  ext z
  simp only [mem_preimage,mem_Iic]
  rw [le_div_iff₀ hσ,mul_comm]

/-- An early stop has probability at most twice an adverse terminal belief. -/
theorem early_stop_probability (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) (m : ℝ) :
    μ.real {w | firstContact a s m Y w < limitQ s a} ≤ 2*Phi (-(m/Real.sqrt (s-2*a))) := by
  obtain ⟨hQ,_,hvQ⟩ := limitQ_active hs ha hsa
  let X := fun (t : ℝ) (w : Ω) => m+Y (max t 0) w
  have hX0 (t : ℝ) (ht : 0 ≤ t) (w : Ω) : X t w = m+Y t w := by simp only [X,max_eq_left ht]
  have hx (t : ℝ) : Measurable[F t] (X t) := by
    rcases le_or_gt 0 t with ht | ht
    · have : X t = fun w => m+Y t w := funext (hX0 t ht)
      rw [this]
      exact measurable_const.add (hY.adapted t ht)
    · have : X t = fun _ => m := by
        funext w
        simp only [X,max_eq_right ht.le,hY.start,add_zero]
      rw [this]
      exact measurable_const
  have hset (t : ℝ) (ht : 0 ≤ t) : {w | X (limitQ s a) w ≤ X t w} =
      {w | Y (limitQ s a) w-Y t w ≤ 0} := by
    ext w
    simp only [mem_setOf_eq,hX0 _ hQ.le,hX0 _ ht]
    constructor <;> intro h <;> linarith
  have h := early_probability (μ := μ) (F := F) (X := X) (R := 0) (Q := limitQ s a) hx ?_ ?_
    (firstContact_rule hY hs ha m).measurable
    (Eventually.of_forall (firstContact_rule hY hs ha m).nonneg) ?_
  · refine h.trans_eq ?_
    congr 1
    have h1 : {w | X (limitQ s a) w ≤ 0} = {w | Y (limitQ s a) w-Y 0 w ≤ -m} := by
      ext w
      simp only [mem_setOf_eq,hX0 _ hQ.le,hY.start]
      constructor <;> intro h <;> linarith
    rw [h1,process_cdf hY hs le_rfl hQ,hvQ,neg_div]
    simp [variance]
  · intro t ht htQ A hA
    rw [hset t ht]
    have h1 := (Indep_iff _ _ _).mp (hY.indep t (limitQ s a) ht htQ.le) A
      {w | Y (limitQ s a) w-Y t w ≤ 0} hA ⟨Iic 0,measurableSet_Iic,rfl⟩
    exact (indepSet_iff_measure_inter_eq_mul (F.le t _ hA)
      (measurableSet_le ((hY.measurable _).sub (hY.measurable _)) measurable_const) μ).mpr h1
  · intro t ht htQ
    rw [hset t ht,process_cdf hY hs ht htQ,zero_div,Phi_zero]
  · refine Eventually.of_forall fun w hw => ?_
    have h0 := (firstContact_bounds hs ha m (hY.paths w)).1
    refine ⟨?_,?_⟩
    · apply Continuous.continuousAt
      exact continuous_const.add ((hY.paths w).comp (by fun_prop))
    · rw [hX0 _ h0]
      exact early_contact_low hs ha m (hY.paths w) hw

theorem firstContact_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a) (m : ℝ) :
    Integrable (firstContact a s m Y) μ := by
  apply (integrable_const (limitQ s a)).mono'
    (firstContact_rule hY hs ha m).measurable.aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  have h := firstContact_bounds hs ha m (hY.paths w)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- The closed-form lower bound q_A of Theorem 5, conditional on entry. -/
theorem expected_quantity_bounds (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 < a)
    (hsa : 2*a < s) (m : ℝ) :
    limitQ s a*(2*Phi (m/Real.sqrt (s-2*a))-1) ≤ ∫ w, firstContact a s m Y w ∂μ ∧
    ∫ w, firstContact a s m Y w ∂μ ≤ limitQ s a := by
  have hr := firstContact_rule hY hs ha m
  have hi := firstContact_integrable hY hs ha m
  have hb := fun w => firstContact_bounds hs ha m (hY.paths w)
  constructor
  · apply quantity_from_probability (limitQ_nonneg s a) hr.measurable hi
      (Eventually.of_forall fun w => (hb w).1) (Eventually.of_forall fun w => (hb w).2)
    refine (early_stop_probability hY hs ha hsa m).trans_eq ?_
    rw [Phi_neg]
  · exact (quantity_bounds hi (Eventually.of_forall fun w => (hb w).1)
      (Eventually.of_forall fun w => (hb w).2)).2

end
end IA
