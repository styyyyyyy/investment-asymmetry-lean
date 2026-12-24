import IA.Comparison

/-! One-sided probability bound without a reflection theorem at a random time.
Only deterministic-time independence of the sign of the remaining increment
and a median bound enter. The rational grids need not be nested sequences. -/
noncomputable section
open Set ProbabilityTheory MeasureTheory Filter Topology
namespace IA
variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
variable {μ : Measure Ω} {F : Filtration ℝ m₀}
variable {X : ℝ → Ω → ℝ} {R Q : ℝ}

def downAt (X : ℝ → Ω → ℝ) (Q R : ℝ) (t : ℚ) : Set Ω :=
  {w | 0 ≤ (t:ℝ) ∧ (t:ℝ) < Q ∧ X t w < R}

def crossing (X : ℝ → Ω → ℝ) (Q R : ℝ) (s : Finset ℚ) : Set Ω :=
  {w | ∃ t ∈ s, w ∈ downAt X Q R t}

theorem down_meas (hx : ∀ t, Measurable[F t] (X t)) (Q R : ℝ) (t : ℚ) :
    MeasurableSet[F t] (downAt X Q R t) := by
  by_cases h : 0 ≤ (t:ℝ) ∧ (t:ℝ) < Q
  · have he : downAt X Q R t = {w | X t w < R} := by
      ext w
      simp [downAt,h.1,h.2]
    rw [he]
    exact measurableSet_lt (hx t) measurable_const
  · have he : downAt X Q R t = ∅ := by
      ext w
      simp only [downAt,mem_setOf_eq,notMem_empty,iff_false]
      exact fun hw => h ⟨hw.1,hw.2.1⟩
    rw [he]
    exact @MeasurableSet.empty Ω (F (t : ℝ))

omit m₀ in
theorem crossing_meas {m : MeasurableSpace Ω} (s : Finset ℚ)
    (h : ∀ t ∈ s, MeasurableSet[m] (downAt X Q R t)) :
    MeasurableSet[m] (crossing X Q R s) := by
  have he : crossing X Q R s = ⋃ t ∈ s, downAt X Q R t := by
    ext w
    simp [crossing]
  rw [he]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.iUnion
  exact h t

variable [IsProbabilityMeasure μ]

/-- Peel off the latest date and count only paths newly crossing at it. -/
theorem finite_crossing (hx : ∀ t, Measurable[F t] (X t))
    (ind : ∀ t : ℝ, 0 ≤ t → t < Q → ∀ B : Set Ω, MeasurableSet[F t] B →
      IndepSet B {w | X Q w ≤ X t w} μ)
    (med : ∀ t : ℝ, 0 ≤ t → t < Q → 1/2 ≤ μ.real {w | X Q w ≤ X t w})
    (R : ℝ) (s : Finset ℚ) :
    μ.real (crossing X Q R s) ≤ 2*μ.real (crossing X Q R s ∩ {w | X Q w ≤ R}) := by
  induction s using Finset.induction_on_max with
  | empty => simp [crossing]
  | insert t s ht ih =>
    by_cases h : 0 ≤ (t:ℝ) ∧ (t:ℝ) < Q
    · let C := crossing X Q R s
      let B := downAt X Q R t \ C
      let A := {w | X Q w ≤ R}
      have hc : MeasurableSet[F t] C := by
        apply crossing_meas
        intro u hu
        have hle : (u:ℝ) ≤ (t:ℝ) := by exact_mod_cast (ht u hu).le
        exact F.mono hle _ (down_meas hx Q R u)
      have hb : MeasurableSet[F t] B := (down_meas hx Q R t).diff hc
      have hb' : MeasurableSet B := F.le t _ hb
      have ha : MeasurableSet A :=
        F.le Q _ (measurableSet_le (hx Q) measurable_const)
      have hw : B ∩ {w | X Q w ≤ X t w} ⊆ B ∩ A := by
        intro w hw
        exact ⟨hw.1,le_trans hw.2 hw.1.1.2.2.le⟩
      have hp := measureReal_mono (μ := μ) hw
      have hi := (ind t h.1 h.2 B hb).measure_inter_eq_mul
      have he : μ.real (B ∩ {w | X Q w ≤ X t w}) =
          μ.real B * μ.real {w | X Q w ≤ X t w} := by
        unfold Measure.real
        rw [hi, ENNReal.toReal_mul]
      rw [he] at hp
      have hm := mul_le_mul_of_nonneg_left (med t h.1 h.2)
        (show 0 ≤ μ.real B from ENNReal.toReal_nonneg)
      have hd : Disjoint C B := Set.disjoint_left.mpr (fun _ hC hB => hB.2 hC)
      have heq : crossing X Q R (insert t s) = C ∪ B := by
        ext w
        constructor
        · rintro ⟨u,hu,hw⟩
          rcases Finset.mem_insert.mp hu with hut | hin
          · subst u
            by_cases hdw : w ∈ C
            · exact Or.inl hdw
            · exact Or.inr ⟨hw,hdw⟩
          · exact Or.inl ⟨u,hin,hw⟩
        · rintro (⟨u,hu,hw⟩ | hw)
          · exact ⟨u,Finset.mem_insert_of_mem hu,hw⟩
          · exact ⟨t,Finset.mem_insert_self _ _,hw.1⟩
      change μ.real C ≤ 2*μ.real (C ∩ A) at ih
      change μ.real (crossing X Q R (insert t s)) ≤
        2*μ.real (crossing X Q R (insert t s) ∩ A)
      rw [heq, union_inter_distrib_right, measureReal_union hd hb',
        measureReal_union (hd.mono inter_subset_left inter_subset_left) (hb'.inter ha)]
      linarith only [ih,hm,hp]
    · have he : crossing X Q R (insert t s) = crossing X Q R s := by
        ext w
        simp only [crossing,mem_setOf_eq,Finset.mem_insert]
        constructor
        · rintro ⟨u,he,hu⟩
          rcases he with rfl | hin
          · exact (h ⟨hu.1,hu.2.1⟩).elim
          · exact ⟨u,hin,hu⟩
        · rintro ⟨u,hu,h'⟩
          exact ⟨u,Or.inr hu,h'⟩
      rw [he]
      exact ih

omit m₀ in
theorem rational_crossing {w : Ω} {t : ℝ} (ht : 0 ≤ t) (htQ : t < Q)
    (hc : ContinuousAt (fun u => X u w) t) (hx : X t w < R) :
    ∃ r : ℚ, w ∈ downAt X Q R r := by
  have h : {u : ℝ | X u w < R} ∈ 𝓝 t := hc (Iio_mem_nhds hx)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min htQ (lt_add_of_pos_right t hε))
  refine ⟨r,ht.trans hr.le,(lt_min_iff.mp hr').1,he ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]
  linarith [(lt_min_iff.mp hr').2]

theorem early_probability (hx : ∀ t, Measurable[F t] (X t))
    (ind : ∀ t : ℝ, 0 ≤ t → t < Q → ∀ B : Set Ω, MeasurableSet[F t] B →
      IndepSet B {w | X Q w ≤ X t w} μ)
    (med : ∀ t : ℝ, 0 ≤ t → t < Q → 1/2 ≤ μ.real {w | X Q w ≤ X t w})
    {τ : Ω → ℝ} (ht : Measurable τ) (hn : ∀ᵐ w ∂μ, 0 ≤ τ w)
    (early : ∀ᵐ w ∂μ, τ w < Q →
      ContinuousAt (fun t => X t w) (τ w) ∧ X (τ w) w < R) :
    μ.real {w | τ w < Q} ≤ 2*μ.real {w | X Q w ≤ R} := by
  let B := {w | τ w < Q}
  let E := fun s : Finset ℚ => B ∩ crossing X Q R s
  have hb : MeasurableSet B := measurableSet_lt ht measurable_const
  have he (s : Finset ℚ) : MeasurableSet (E s) :=
    hb.inter (crossing_meas s (fun t _ => F.le t _ (down_meas hx Q R t)))
  let f := fun s : Finset ℚ => (E s).indicator (fun _ => (1:ℝ))
  have lim : Tendsto (fun s => ∫ w, f s w ∂μ) atTop
      (𝓝 (∫ w, B.indicator (fun _ => (1:ℝ)) w ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall (fun s =>
        ((integrable_const (μ := μ) (1:ℝ)).indicator (he s)).aestronglyMeasurable)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun w => ?_
      by_cases h : w ∈ E s <;> simp [f,h]
    · exact integrable_const _
    · filter_upwards [hn,early] with w hn' he'
      apply tendsto_const_nhds.congr'
      by_cases h : w ∈ B
      · obtain ⟨hc,hw⟩ := he' h
        obtain ⟨r,hr⟩ := rational_crossing hn' h hc hw
        filter_upwards [eventually_ge_atTop ({r} : Finset ℚ)] with s hs
        have hx' : w ∈ E s := ⟨h,r,hs (by simp : r ∈ ({r} : Finset ℚ)),hr⟩
        simp [f,h,hx']
      · exact Eventually.of_forall (fun s => by simp [f,E,h])
  have bound (s : Finset ℚ) : (∫ w, f s w ∂μ) ≤ 2*μ.real {w | X Q w ≤ R} := by
    unfold f
    rw [integral_indicator (he s),setIntegral_const,smul_eq_mul,mul_one]
    exact (measureReal_mono (μ := μ) (show E s ⊆ crossing X Q R s from inter_subset_right)).trans
      ((finite_crossing hx ind med R s).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num)))
  have result := le_of_tendsto lim (Eventually.of_forall bound)
  rw [integral_indicator hb,setIntegral_const,smul_eq_mul,mul_one] at result
  exact result

end IA
