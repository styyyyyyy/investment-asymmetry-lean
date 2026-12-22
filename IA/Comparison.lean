import IA.Static
import IA.Stopping

/-! Comparison of static and dynamic policies, after filtering. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IA

theorem nonentry {ι : Type*} (stat : ℝ → ℝ) (dyn : ι → ℝ)
    (embed : ∀ q, 0 < q → ∃ i, stat q ≤ dyn i)
    (decline : ∀ i, dyn i ≤ stat 0) : ∀ q, 0 < q → stat q ≤ stat 0 := by
  intro q hq
  obtain ⟨i,h⟩ := embed q hq
  exact h.trans (decline i)

theorem exit_bounds {S D : Set ℝ} {c : ℝ} (h : D ⊆ S) (hc : c ∈ D)
    (hs : ∀ x ∈ S, 0 ≤ x) : sInf S ≤ sInf D ∧ sInf D ≤ c := by
  have hb : BddBelow S := ⟨0,hs⟩
  exact ⟨le_csInf ⟨c,hc⟩ (fun _ hx => csInf_le hb (h hx)),
    csInf_le (hb.mono h) hc⟩

theorem static_cut {d : ℝ → ℝ} {q b : ℝ} (hd : StrictAntiOn d (Ioi 0))
    (hq : 0 < q) (hb : 0 < b) (zero : d q = 0) (sign : d b ≤ 0) : q ≤ b := by
  by_contra! hn
  have h := hd hb hq hn
  linarith

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem rule_order {b t : Ω → ℝ} {a d : ℝ} (had : a ≤ d)
    (ht : ∀ᵐ ω ∂μ, 0 ≤ t ω) (hb : ∀ᵐ ω ∂μ, b ω ≤ 0)
    (ia : Integrable (fun ω => Real.exp (a*t ω)*b ω) μ)
    (id' : Integrable (fun ω => Real.exp (d*t ω)*b ω) μ) :
    (∫ ω, Real.exp (d*t ω)*b ω ∂μ) ≤ ∫ ω, Real.exp (a*t ω)*b ω ∂μ := by
  apply integral_mono_ae id' ia
  filter_upwards [ht,hb] with ω ht' hb'
  exact cost_order had ht' _ hb'

theorem zero_quantity {τ : Ω → ℝ} (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (zero : (∫ ω, τ ω ∂μ) = 0) :
    τ =ᵐ[μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hn hi).mp zero

variable [IsProbabilityMeasure μ]

theorem quantity_bounds {τ : Ω → ℝ} {Q : ℝ} (hi : Integrable τ μ)
    (hl : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (hu : ∀ᵐ ω ∂μ, τ ω ≤ Q) :
    0 ≤ (∫ ω, τ ω ∂μ) ∧ (∫ ω, τ ω ∂μ) ≤ Q := by
  refine ⟨integral_nonneg_of_ae hl, ?_⟩
  have h := integral_mono_ae hi (integrable_const Q) hu
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

/-- Survival on A forces the full horizon. No independence of τ and A is used. -/
theorem survival_bound {τ : Ω → ℝ} {A : Set Ω} {Q : ℝ}
    (hA : MeasurableSet A) (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (hs : ∀ᵐ ω ∂μ, ω ∈ A → τ ω = Q) :
    Q * μ.real A ≤ ∫ ω, τ ω ∂μ := by
  have h : (∫ ω, A.indicator (fun _ => Q) ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
    apply integral_mono_ae ((integrable_const Q).indicator hA) hi
    filter_upwards [hn,hs] with ω hω e
    by_cases hx : ω ∈ A
    · rw [indicator_of_mem hx, e hx]
    · rw [indicator_of_notMem hx]
      exact hω
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

theorem comparison {τ : Ω → ℝ} {q Q p : ℝ} {A : Set Ω} {d : ℝ → ℝ}
    (hq : 0 ≤ q) (hi : Integrable τ μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hA : MeasurableSet A) (href : μ.real A = 2*p-1)
    (survive : 0 < q → ∀ᵐ ω ∂μ, ω ∈ A → τ ω = Q)
    (hd : StrictAntiOn d (Ioi 0)) (foc : 0 < q → d q = 0)
    (hb : 0 < Q*(2*p-1)) (hs : d (Q*(2*p-1)) ≤ 0) :
    q ≤ ∫ ω, τ ω ∂μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    exact integral_nonneg_of_ae hn
  · have hl := survival_bound hA hi hn (survive h)
    rw [href] at hl
    exact (static_cut hd h hb (foc h) hs).trans hl

end Probability

theorem high_prior {f b : ℝ → ℝ} {Q : ℝ}
    (ht : Tendsto b atTop (𝓝 0))
    (lower : ∀ᶠ m in atTop, Q-b m ≤ f m)
    (upper : ∀ᶠ m in atTop, f m ≤ Q) :
    Tendsto f atTop (𝓝 Q) := by
  have hl : Tendsto (fun m => Q-b m) atTop (𝓝 Q) := by
    simpa using (tendsto_const_nhds (x := Q)).sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds lower upper

theorem investment_gap {f g w a b : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hf : ∀ᶠ x in atTop, |f x-w x| ≤ a x)
    (hg : ∀ᶠ x in atTop, |g x-w x| ≤ b x) :
    Tendsto (fun x => f x-g x) atTop (𝓝 0) := by
  have hu : Tendsto (fun x => a x+b x) atTop (𝓝 0) := by simpa using ha.add hb
  have hl : Tendsto (fun x => -(a x+b x)) atTop (𝓝 0) := by simpa using hu.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hf,hg] with x h1 h2
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2]
  · filter_upwards [hf,hg] with x h1 h2
    linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

end IA
