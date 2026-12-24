import IA.Threshold
import IA.Envelope

/-! From grid recursion to continuous time. A learning process is the posterior
mean, centered at its starting value, with its clock s - s_t. Rules are stopping
times of its filtration. Rounding a rule up to a grid and letting the mesh shrink
transfers every bound on the recursion to every bounded rule. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

/-- Posterior innovations after a state with posterior variance s. -/
structure LearningProcess {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ m₀) (s : ℝ) (Y : ℝ → Ω → ℝ) : Prop where
  adapted : ∀ t, 0 ≤ t → Measurable[F t] (Y t)
  measurable : ∀ t, Measurable (Y t)
  start : ∀ w, Y 0 w = 0
  paths : ∀ w, Continuous (fun t => Y t w)
  law : ∀ u t, 0 ≤ u → u ≤ t →
    μ.map (fun w => Y t w-Y u w) = gaussianReal 0 (variance s u-variance s t).toNNReal
  indep : ∀ u t, 0 ≤ u → u ≤ t →
    Indep (F u) (MeasurableSpace.comap (fun w => Y t w-Y u w) inferInstance) μ

/-- A stopping rule: a nonnegative stopping time of the information filtration. -/
structure IsRule {Ω : Type*} [m₀ : MeasurableSpace Ω] (F : Filtration ℝ m₀)
    (τ : Ω → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ τ w
  adapted : ∀ t, MeasurableSet[F t] {w | τ w ≤ t}

theorem IsRule.stopping {Ω : Type*} [m₀ : MeasurableSpace Ω] {F : Filtration ℝ m₀}
    {τ : Ω → ℝ} (h : IsRule F τ) : IsStoppingTime F (fun w => (τ w : WithTop ℝ)) := by
  intro t
  simpa using h.adapted t

/-- Normalized loss from stopping at τ. -/
def ruleLoss {Ω : Type*} (a s m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp (a*τ w)*ell (variance s (τ w)) (m+Y (τ w) w)

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ℝ m₀} {s a : ℝ} {Y : ℝ → Ω → ℝ}

theorem IsRule.measurable {τ : Ω → ℝ} (h : IsRule F τ) : Measurable τ :=
  measurable_of_Iic (fun t => F.le t _ (h.adapted t))

theorem ruleLoss_measurable (hY : LearningProcess μ F s Y) {τ : Ω → ℝ} (h : Measurable τ)
    (a m : ℝ) : Measurable (ruleLoss a s m Y τ) := by
  have h1 : Measurable (Function.uncurry Y) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun w => hY.paths w) (fun t => (hY.measurable t).stronglyMeasurable)).measurable
  have h2 : Measurable (fun w => Y (τ w) w) := h1.comp (h.prodMk measurable_id)
  unfold ruleLoss ell variance
  fun_prop

theorem ruleLoss_nonneg (a s m : ℝ) (Y : ℝ → Ω → ℝ) (τ : Ω → ℝ) (w : Ω) :
    0 ≤ ruleLoss a s m Y τ w := (mul_pos (Real.exp_pos _) (ell_pos _ _)).le

theorem ruleLoss_le (hs : 0 < s) (ha : 0 ≤ a) {τ : Ω → ℝ} {T : ℝ} {w : Ω}
    (h0 : 0 ≤ τ w) (hT : τ w ≤ T) (m : ℝ) (Y : ℝ → Ω → ℝ) :
    ruleLoss a s m Y τ w ≤ Real.exp (a*T) := by
  have h1 := ell_le_one (variance_pos hs h0) (m+Y (τ w) w)
  calc _ ≤ Real.exp (a*τ w)*1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT ha)

variable [IsProbabilityMeasure μ]

theorem ruleLoss_integrable (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    Integrable (ruleLoss a s m Y τ) μ := by
  apply (integrable_const (Real.exp (a*T))).mono'
    (ruleLoss_measurable hY h.measurable a m).aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (ruleLoss_nonneg _ _ _ _ _ _)]
  exact ruleLoss_le hs ha (h.nonneg w) (hT w) m Y

/-- Gaussian law of one posterior increment, in standard units. -/
theorem increment_law (hY : LearningProcess μ F s Y) (hs : 0 < s) {u t : ℝ}
    (hu : 0 ≤ u) (ht : u ≤ t) :
    μ.map (fun w => Y t w-Y u w) =
      stdLaw.map (fun z => exposure (variance s u) (t-u)*z) := by
  rw [hY.law u t hu ht,scale_law]
  congr 1
  apply NNReal.eq
  have h1 := exposure_sq (variance_pos hs hu) (sub_nonneg.mpr ht)
  rw [update hs hu (sub_nonneg.mpr ht),add_sub_cancel] at h1
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (variance_anti hs hu ht))]
  exact h1.symm

/-- Integrate out the next increment on a current event. -/
theorem freeze (hY : LearningProcess μ F s Y) (hs : 0 < s) {u t : ℝ}
    (hu : 0 ≤ u) (ht : u ≤ t) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[F u] A) (m : ℝ) :
    ∫ w in A, f (m+Y t w) ∂μ =
    ∫ w in A, (∫ z, f (m+Y u w+exposure (variance s u) (t-u)*z) ∂stdLaw) ∂μ := by
  have hA' : MeasurableSet A := F.le u _ hA
  let X : Ω → ℝ × ℝ := fun w => (A.indicator (fun _ => (1:ℝ)) w,Y u w)
  let ξ : Ω → ℝ := fun w => Y t w-Y u w
  have hXF : Measurable[F u] X := by
    apply Measurable.prodMk
    · exact Measurable.indicator measurable_const hA
    · exact hY.adapted u hu
  have hX : Measurable X := hXF.mono (F.le u) le_rfl
  have hξ : Measurable ξ := (hY.measurable t).sub (hY.measurable u)
  have hind : IndepFun X ξ μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hY.indep u t hu ht) hXF.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable).mp hind
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1*f (m+p.1.2+p.2)
  have hG : Continuous G := by fun_prop
  have h1 : ∫ w in A, f (m+Y t w) ∂μ = ∫ w, G (X w,ξ w) ∂μ := by
    rw [← integral_indicator hA']
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ A
    · simp only [G,X,ξ,indicator_of_mem hw,one_mul]
      congr 1
      ring
    · simp only [G,X,ξ,indicator_of_notMem hw,zero_mul]
  have h2 : ∫ w in A, (∫ z, f (m+Y u w+exposure (variance s u) (t-u)*z) ∂stdLaw) ∂μ =
      ∫ w, (∫ y, G (X w,y) ∂(μ.map ξ)) ∂μ := by
    rw [← integral_indicator hA']
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    have h3 : ∫ y, G (X w,y) ∂(μ.map ξ) =
        ∫ z, G (X w,exposure (variance s u) (t-u)*z) ∂stdLaw := by
      have hl : μ.map ξ = stdLaw.map (fun z => exposure (variance s u) (t-u)*z) :=
        increment_law hY hs hu ht
      rw [hl]
      have hGw : Continuous (fun y => G (X w,y)) := hG.comp (by fun_prop)
      exact integral_map (f := fun y => G (X w,y))
        (φ := fun z => exposure (variance s u) (t-u)*z) (by fun_prop) hGw.aestronglyMeasurable
    change _ = ∫ y, G (X w,y) ∂(μ.map ξ)
    rw [h3]
    by_cases hw : w ∈ A
    · simp only [G,X,indicator_of_mem hw,one_mul]
    · simp only [G,X,indicator_of_notMem hw,zero_mul,integral_zero]
  rw [h1,h2]
  have hprob : IsProbabilityMeasure (μ.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  have hprobX : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  rw [← integral_map (f := G) (φ := fun w => (X w,ξ w)) (hX.prodMk hξ).aemeasurable
    hG.aestronglyMeasurable,hmap]
  have hint : Integrable G ((μ.map X).prod (μ.map ξ)) := by
    rw [← hmap]
    rw [integrable_map_measure hG.aestronglyMeasurable (hX.prodMk hξ).aemeasurable]
    apply (integrable_const (1:ℝ)).mono' (hG.measurable.comp (hX.prodMk hξ)).aestronglyMeasurable
    refine Eventually.of_forall fun w => ?_
    simp only [Function.comp_apply,G,X,Real.norm_eq_abs,abs_mul]
    have h4 : |A.indicator (fun _ => (1:ℝ)) w| ≤ 1 := by
      by_cases hw : w ∈ A <;> simp [hw]
    exact mul_le_one₀ h4 (abs_nonneg _) (hb _)
  rw [integral_prod _ hint]
  rw [integral_map hX.aemeasurable]
  exact hint.aestronglyMeasurable.integral_prod_right'

theorem class_process_integrable {f : ℝ → ℝ → ℝ} (hf : LossClass f)
    (hY : LearningProcess μ F s Y) {v : ℝ} (hv : 0 < v) (t m c : ℝ) :
    Integrable (fun w => c*f v (m+Y t w)) μ := by
  apply Integrable.const_mul
  apply (integrable_const (1:ℝ)).mono'
  · exact ((hf.cont_mean hv).measurable.comp
      (measurable_const.add (hY.measurable t))).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.nonneg v _ hv)]
    exact hf.le_one v _ hv

/-- One recursion step for the process, on a current event. -/
theorem process_step (hY : LearningProcess μ F s Y) (hs : 0 < s) {δ : ℝ} (hδ : 0 ≤ δ)
    (k j : ℕ) {A : Set Ω} (hA : MeasurableSet[F (k*δ)] A) (a m : ℝ) :
    ∫ w in A, Real.exp (a*((k+1:ℕ)*δ))*
      gridLoss a δ j (variance s ((k+1:ℕ)*δ)) (m+Y ((k+1:ℕ)*δ) w) ∂μ =
    ∫ w in A, Real.exp (a*(k*δ))*
      stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w) ∂μ := by
  have hk : 0 ≤ (k:ℝ)*δ := by positivity
  have hcast : ((k+1:ℕ):ℝ)*δ = k*δ+δ := by push_cast; ring
  have hv : 0 < variance s ((k+1:ℕ)*δ) := variance_pos hs (by positivity)
  have hc := gridLoss_class hδ a j
  have h := freeze hY hs hk (show (k:ℝ)*δ ≤ (k+1:ℕ)*δ by rw [hcast]; linarith)
    (hc.cont_mean hv) (fun x => by rw [abs_of_nonneg (hc.nonneg _ _ hv)]; exact hc.le_one _ _ hv)
    hA m
  have hd : ((k+1:ℕ):ℝ)*δ-k*δ = δ := by rw [hcast]; ring
  rw [hd] at h
  rw [integral_const_mul,h,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have he : Real.exp (a*((k+1:ℕ)*δ)) = Real.exp (a*(k*δ))*Real.exp (a*δ) := by
    rw [← Real.exp_add,hcast,mul_add]
  simp only [stepLoss]
  rw [grid_variance hs hδ k,he,mul_assoc]

/-- No grid rule beats the recursion, on any current event. -/
theorem grid_rule_bound (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) {δ : ℝ}
    (hδ : 0 < δ) {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) (n : ℕ) :
    ∀ j k, k+j = n → ∀ A : Set Ω, MeasurableSet[F (k*δ)] A →
      (∀ w ∈ A, ∃ i : ℕ, k ≤ i ∧ i ≤ n ∧ τ w = i*δ) →
      ∫ w in A, Real.exp (a*(k*δ))*gridLoss a δ j (variance s (k*δ)) (m+Y (k*δ) w) ∂μ ≤
      ∫ w in A, ruleLoss a s m Y τ w ∂μ := by
  have hint := ruleLoss_integrable hY hs ha h hT m
  intro j
  induction j with
  | zero =>
    intro k hk A hA hgrid
    have hA' : MeasurableSet A := F.le _ _ hA
    apply le_of_eq
    apply setIntegral_congr_fun hA'
    intro w hw
    obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
    have : i = k := by omega
    subst this
    simp only [ruleLoss,h3,gridLoss]
  | succ j ih =>
    intro k hk A hA hgrid
    have hS : MeasurableSet[F (k*δ)] {w | τ w ≤ k*δ} := h.adapted _
    have hS' : MeasurableSet {w | τ w ≤ k*δ} := F.le _ _ hS
    have hA' : MeasurableSet A := F.le _ _ hA
    have hA2 : MeasurableSet[F (k*δ)] (A \ {w | τ w ≤ k*δ}) := hA.diff hS
    have hv : 0 < variance s (k*δ) := variance_pos hs (by positivity)
    have hc := gridLoss_class hδ.le a (j+1)
    have hi1 := class_process_integrable hc hY hv (k*δ) m (Real.exp (a*(k*δ)))
    rw [← integral_inter_add_diff hS' hi1.integrableOn,
      ← integral_inter_add_diff hS' hint.integrableOn]
    apply add_le_add
    · apply setIntegral_mono_on hi1.integrableOn hint.integrableOn (hA'.inter hS')
      rintro w ⟨hw,hw2⟩
      obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
      have h4 : (i:ℝ)*δ ≤ k*δ := by rw [← h3]; exact hw2
      have h5 : (i:ℝ) ≤ k := le_of_mul_le_mul_right h4 hδ
      have h6 : i = k := le_antisymm (by exact_mod_cast h5) h1
      subst h6
      simp only [ruleLoss,h3]
      exact mul_le_mul_of_nonneg_left (gridLoss_le _ _ _ _ _) (Real.exp_pos _).le
    · have hstepint : Integrable (fun w => Real.exp (a*(k*δ))*
          stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w)) μ := by
        have hcj := gridLoss_class hδ.le a j
        apply Integrable.const_mul
        apply (integrable_const (Real.exp (a*δ))).mono'
        · apply Measurable.aestronglyMeasurable
          have : Continuous (stepLoss a δ (gridLoss a δ j) (variance s (k*δ))) := by
            have h1 : Continuous (fun x : ℝ => ((variance s (k*δ),x) : ℝ × ℝ)) := by fun_prop
            exact (hcj.step_cont hδ.le a).comp_continuous h1 (fun _ => hv)
          exact this.measurable.comp (measurable_const.add (hY.measurable _))
        · refine Eventually.of_forall fun w => ?_
          rw [Real.norm_eq_abs,abs_of_nonneg (hcj.step_nonneg hv hδ.le a _)]
          have hvv := variance_pos hv hδ.le
          apply mul_le_of_le_one_right (Real.exp_pos _).le
          calc _ ≤ ∫ _z : ℝ, (1:ℝ) ∂stdLaw :=
                integral_mono (hcj.integrable hvv _ _) (integrable_const _)
                  (fun z => hcj.le_one _ _ hvv)
            _ = 1 := by simp
      calc _ ≤ ∫ w in A \ {w | τ w ≤ k*δ}, Real.exp (a*(k*δ))*
            stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w) ∂μ := by
            apply integral_mono hi1.integrableOn hstepint.integrableOn
            intro w
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = _ := (process_step hY hs hδ.le k j hA2 a m).symm
        _ ≤ _ := by
            apply ih (k+1) (by omega)
            · apply F.mono _ _ hA2
              push_cast
              nlinarith
            · rintro w ⟨hw,hw2⟩
              obtain ⟨i,h1,h2,h3⟩ := hgrid w hw
              refine ⟨i,?_,h2,h3⟩
              rcases h1.eq_or_lt with h4 | h4
              · exfalso
                apply hw2
                change τ w ≤ k*δ
                rw [h3,h4]
              · exact h4

/-- Some grid rule attains the recursion. -/
theorem grid_rule_exists (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) {δ : ℝ}
    (hδ : 0 < δ) (m : ℝ) (n : ℕ) :
    ∀ j k, k+j = n → ∃ τ : Ω → ℝ, IsRule F τ ∧
      (∀ w, ∃ i : ℕ, k ≤ i ∧ i ≤ n ∧ τ w = i*δ) ∧
      ∀ A : Set Ω, MeasurableSet[F (k*δ)] A →
      ∫ w in A, ruleLoss a s m Y τ w ∂μ =
      ∫ w in A, Real.exp (a*(k*δ))*gridLoss a δ j (variance s (k*δ)) (m+Y (k*δ) w) ∂μ := by
  intro j
  induction j with
  | zero =>
    intro k hk
    refine ⟨fun _ => k*δ,⟨fun _ => by positivity,fun t => ?_⟩,
      fun _ => ⟨k,le_rfl,by omega,rfl⟩,fun A _ => rfl⟩
    by_cases h : (k:ℝ)*δ ≤ t <;> simp [h]
  | succ j ih =>
    intro k hk
    obtain ⟨τ,hτ,hgrid,heq⟩ := ih (k+1) (by omega)
    have hk0 : 0 ≤ (k:ℝ)*δ := by positivity
    have hv : 0 < variance s (k*δ) := variance_pos hs hk0
    have hcj := gridLoss_class hδ.le a j
    let S : Set Ω := {w | ell (variance s (k*δ)) (m+Y (k*δ) w) ≤
      stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w)}
    have hcontS : Continuous (stepLoss a δ (gridLoss a δ j) (variance s (k*δ))) := by
      have h1 : Continuous (fun x : ℝ => ((variance s (k*δ),x) : ℝ × ℝ)) := by fun_prop
      exact (hcj.step_cont hδ.le a).comp_continuous h1 (fun _ => hv)
    have hYm : Measurable[F (k*δ)] (fun w => m+Y (k*δ) w) :=
      measurable_const.add (hY.adapted _ hk0)
    have hS : MeasurableSet[F (k*δ)] S :=
      measurableSet_le ((ell_class.cont_mean hv).measurable.comp hYm)
        (hcontS.measurable.comp hYm)
    have hS' : MeasurableSet S := F.le _ _ hS
    classical
    let ρ : Ω → ℝ := fun w => if w ∈ S then k*δ else τ w
    have hτk (w : Ω) : k*δ < τ w := by
      obtain ⟨i,h1,_,h3⟩ := hgrid w
      rw [h3]
      apply mul_lt_mul_of_pos_right _ hδ
      exact_mod_cast h1
    have hρ : IsRule F ρ := by
      refine ⟨fun w => ?_,fun t => ?_⟩
      · by_cases hw : w ∈ S <;> simp only [ρ,hw,if_true,if_false]
        · exact hk0
        · exact hτ.nonneg w
      · by_cases ht : (k:ℝ)*δ ≤ t
        · have he : {w | ρ w ≤ t} = S ∪ {w | τ w ≤ t} := by
            ext w
            by_cases hw : w ∈ S <;> simp [ρ,hw,ht]
          rw [he]
          exact (F.mono ht _ hS).union (hτ.adapted t)
        · have he : {w | ρ w ≤ t} = ∅ := by
            ext w
            simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_le]
            by_cases hw : w ∈ S <;> simp only [ρ,hw,if_true,if_false]
            · exact not_le.mp ht
            · exact (not_le.mp ht).trans (hτk w)
          rw [he]
          exact @MeasurableSet.empty _ (F t)
    have hρgrid (w : Ω) : ∃ i : ℕ, k ≤ i ∧ i ≤ n ∧ ρ w = i*δ := by
      by_cases hw : w ∈ S
      · exact ⟨k,le_rfl,by omega,by simp [ρ,hw]⟩
      · obtain ⟨i,h1,h2,h3⟩ := hgrid w
        exact ⟨i,by omega,h2,by simp [ρ,hw,h3]⟩
    have hρT (w : Ω) : ρ w ≤ n*δ := by
      obtain ⟨i,_,h2,h3⟩ := hρgrid w
      rw [h3]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hδ.le
    refine ⟨ρ,hρ,hρgrid,?_⟩
    intro A hA
    have hA' : MeasurableSet A := F.le _ _ hA
    have hA2 : MeasurableSet[F (k*δ)] (A \ S) := hA.diff hS
    have hi1 := class_process_integrable (gridLoss_class hδ.le a (j+1)) hY hv (k*δ) m
      (Real.exp (a*(k*δ)))
    have hi2 := ruleLoss_integrable hY hs ha hρ hρT m
    rw [← integral_inter_add_diff hS' hi2.integrableOn,
      ← integral_inter_add_diff hS' hi1.integrableOn]
    congr 1
    · apply setIntegral_congr_fun (hA'.inter hS')
      rintro w ⟨_,hw⟩
      have hw' : ell (variance s (k*δ)) (m+Y (k*δ) w) ≤
        stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w) := hw
      simp only [ruleLoss,ρ,if_pos hw,gridLoss,min_eq_left hw']
    · have h1 : ∫ w in A \ S, ruleLoss a s m Y ρ w ∂μ =
          ∫ w in A \ S, ruleLoss a s m Y τ w ∂μ := by
        apply setIntegral_congr_fun (hA'.diff hS')
        rintro w ⟨_,hw⟩
        simp only [ruleLoss,ρ,if_neg hw]
      rw [h1,heq (A \ S) (F.mono (by push_cast; nlinarith) _ hA2),
        process_step hY hs hδ.le k j hA2 a m]
      apply setIntegral_congr_fun (hA'.diff hS')
      rintro w ⟨_,hw⟩
      have hw' : ¬ ell (variance s (k*δ)) (m+Y (k*δ) w) ≤
        stepLoss a δ (gridLoss a δ j) (variance s (k*δ)) (m+Y (k*δ) w) := hw
      simp only [gridLoss,min_eq_right (le_of_not_ge hw')]

/-- Round a rule strictly up to the grid of mesh δ. -/
def roundUp (δ : ℝ) (τ : Ω → ℝ) (w : Ω) : ℝ := (⌊τ w/δ⌋₊+1:ℕ)*δ

omit [IsProbabilityMeasure μ] in
theorem roundUp_bounds {δ : ℝ} (hδ : 0 < δ) {τ : Ω → ℝ} {w : Ω} (h : 0 ≤ τ w) :
    τ w < roundUp δ τ w ∧ roundUp δ τ w ≤ τ w+δ := by
  unfold roundUp
  have h1 := Nat.lt_floor_add_one (τ w/δ)
  have h2 := Nat.floor_le (div_nonneg h hδ.le)
  rw [div_lt_iff₀ hδ] at h1
  rw [le_div_iff₀ hδ] at h2
  push_cast
  constructor <;> linarith

theorem IsRule.lt_measurable {τ : Ω → ℝ} (h : IsRule F τ) {r t : ℝ} (hr : r ≤ t) :
    MeasurableSet[F t] {w | τ w < r} := by
  have he : {w | τ w < r} = ⋃ n : ℕ, {w | τ w ≤ r-1/((n:ℝ)+1)} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
      exact ⟨n,by linarith⟩
    · rintro ⟨n,hn⟩
      have : 0 < 1/((n:ℝ)+1) := by positivity
      linarith
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply F.mono _ _ (h.adapted _)
  have : 0 < 1/((n:ℝ)+1) := by positivity
  linarith

theorem roundUp_rule {δ : ℝ} (hδ : 0 < δ) {τ : Ω → ℝ} (h : IsRule F τ) :
    IsRule F (roundUp δ τ) := by
  refine ⟨fun w => (h.nonneg w).trans (roundUp_bounds hδ (h.nonneg w)).1.le,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : {w | roundUp δ τ w ≤ t} = ∅ := by
      ext w
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_le]
      exact ht.trans_le ((h.nonneg w).trans (roundUp_bounds hδ (h.nonneg w)).1.le)
    rw [he]
    exact @MeasurableSet.empty _ (F t)
  have he : {w | roundUp δ τ w ≤ t} = {w | τ w < ⌊t/δ⌋₊*δ} := by
    ext w
    simp only [mem_setOf_eq,roundUp]
    rw [← le_div_iff₀ hδ,← Nat.le_floor_iff (div_nonneg ht hδ.le),Nat.succ_le_iff,
      Nat.floor_lt (div_nonneg (h.nonneg w) hδ.le),div_lt_iff₀ hδ]
  rw [he]
  apply h.lt_measurable
  have := Nat.floor_le (div_nonneg ht hδ.le)
  rwa [le_div_iff₀ hδ] at this

/-- The recursion value is a lower bound for the loss of every bounded rule. -/
theorem rule_lower (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a)
    {τ : Ω → ℝ} {T : ℝ} (h : IsRule F τ) (hT : ∀ w, τ w ≤ T) (m : ℝ) :
    minLoss a s m ≤ ∫ w, ruleLoss a s m Y τ w ∂μ := by
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by simp only [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := by
    simp only [δ]
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hup (n : ℕ) (w : Ω) : roundUp (δ n) τ w ≤ T+1 := by
    linarith [(roundUp_bounds (hδ n) (h.nonneg w)).2,hT w,hδ1 n]
  have hconv : Tendsto (fun n => ∫ w, ruleLoss a s m Y (roundUp (δ n) τ) w ∂μ) atTop
      (𝓝 (∫ w, ruleLoss a s m Y τ w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (a*(T+1)))
    · exact fun n => (ruleLoss_measurable hY (roundUp_rule (hδ n) h).measurable a m).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (ruleLoss_nonneg _ _ _ _ _ _)]
      exact ruleLoss_le hs ha ((roundUp_rule (hδ n) h).nonneg w) (hup n w) m Y
    · refine Eventually.of_forall fun w => ?_
      have ht : Tendsto (fun n => roundUp (δ n) τ w) atTop (𝓝 (τ w)) := by
        have h1 : Tendsto (fun n => τ w+δ n) atTop (𝓝 (τ w)) := by
          simpa using hlim.const_add (τ w)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
          (fun n => (roundUp_bounds (hδ n) (h.nonneg w)).1.le)
          (fun n => (roundUp_bounds (hδ n) (h.nonneg w)).2)
      have hv := variance_pos hs (h.nonneg w)
      have hvar : ContinuousAt (variance s) (τ w) := by
        have : 1+s*τ w ≠ 0 := by have := mul_nonneg hs.le (h.nonneg w); positivity
        unfold variance
        fun_prop (disch := assumption)
      have hpair : Tendsto (fun n => ((variance s (roundUp (δ n) τ w),
          m+Y (roundUp (δ n) τ w) w) : ℝ × ℝ)) atTop
          (𝓝 (variance s (τ w),m+Y (τ w) w)) :=
        (hvar.tendsto.comp ht).prodMk_nhds
          ((((hY.paths w).tendsto _).comp ht).const_add m)
      have hell := (ell_cont.continuousAt (goodState_open.mem_nhds
        (show ((variance s (τ w),m+Y (τ w) w) : ℝ × ℝ) ∈ goodState from hv))).tendsto.comp hpair
      have hexp : Tendsto (fun n => Real.exp (a*roundUp (δ n) τ w)) atTop
          (𝓝 (Real.exp (a*τ w))) :=
        (Real.continuous_exp.tendsto _).comp (ht.const_mul a)
      exact hexp.mul hell
  apply ge_of_tendsto hconv
  refine Eventually.of_forall fun n => ?_
  let N := ⌊(T+1)/δ n⌋₊+1
  have hb := grid_rule_bound hY hs ha (hδ n) (roundUp_rule (hδ n) h) (hup n) m N N 0 (by omega)
    univ MeasurableSet.univ ?_
  · simp only [Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,one_mul,setIntegral_univ,
      hY.start,add_zero] at hb
    have hv0 : variance s 0 = s := by simp [variance]
    rw [hv0,integral_const,probReal_univ,one_smul] at hb
    exact (minLoss_le_grid hs (hδ n) a m N).trans hb
  · intro w _
    refine ⟨⌊τ w/δ n⌋₊+1,Nat.zero_le _,?_,rfl⟩
    apply Nat.succ_le_succ
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith [hT w]) (hδ n).le

/-- The post-entry value. minLoss is the infimum over bounded stopping rules. -/
theorem value_is_infimum (hY : LearningProcess μ F s Y) (hs : 0 < s) (ha : 0 ≤ a) (m : ℝ) :
    IsGLB {L | ∃ τ : Ω → ℝ, IsRule F τ ∧ (∃ T : ℝ, ∀ w, τ w ≤ T) ∧
      L = ∫ w, ruleLoss a s m Y τ w ∂μ} (minLoss a s m) := by
  constructor
  · rintro _ ⟨τ,h,⟨T,hT⟩,rfl⟩
    exact rule_lower hY hs ha h hT m
  · intro L hL
    apply le_minLoss
    intro δ hδ n
    obtain ⟨τ,hτ,hgrid,heq⟩ := grid_rule_exists hY hs ha hδ m n n 0 (by omega)
    have h1 := heq univ MeasurableSet.univ
    simp only [Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,one_mul,setIntegral_univ,
      hY.start,add_zero] at h1
    have hv0 : variance s 0 = s := by simp [variance]
    rw [hv0,integral_const,probReal_univ,one_smul] at h1
    rw [← h1]
    apply hL
    refine ⟨τ,hτ,⟨n*δ,fun w => ?_⟩,rfl⟩
    obtain ⟨i,_,h2,h3⟩ := hgrid w
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hδ.le

end
end IA
