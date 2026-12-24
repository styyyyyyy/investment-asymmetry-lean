import IA.CurvatureProof
import IA.Crossing

/-! Comparison in Theorem 5(ii) under deterministic-time transition
assumptions. No reflection identity or derivative-order premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IA

theorem quantity_from_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q p : ℝ} {τ : Ω → ℝ}
    (hQ : 0 ≤ Q) (ht : Measurable τ) (hi : Integrable τ μ)
    (hn : ∀ᵐ w ∂μ, 0 ≤ τ w) (hb : ∀ᵐ w ∂μ, τ w ≤ Q)
    (he : μ.real {w | τ w < Q} ≤ 2*(1-p)) :
    Q*(2*p-1) ≤ ∫ w, τ w ∂μ := by
  have hm : MeasurableSet {w | τ w < Q} := measurableSet_lt ht measurable_const
  have hs : ∀ᵐ w ∂μ, w ∈ {w | τ w < Q}ᶜ → τ w = Q := by
    filter_upwards [hb] with w hw
    intro h
    exact le_antisymm hw (le_of_not_gt h)
  have h := survival_bound hm.compl hi hn hs
  rw [measureReal_compl hm, probReal_univ] at h
  exact (mul_le_mul_of_nonneg_left (by linarith : 2*p-1 ≤ 1-μ.real {w | τ w < Q}) hQ).trans h

theorem high_belief_comparison {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ m₀}
    {X : ℝ → Ω → ℝ} {τ : Ω → ℝ} {s m a b K q Q R p : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hQ : 0 < Q) (hq : 0 ≤ q)
    (hu : 0 < Q*(2*p-1))
    (opt : 0 < q → ∀ t, 0 < t → closedGain s m K (fun x => b+a*x) t ≤
       closedGain s m K (fun x => b+a*x) q)
    (sign : deriv (closedGain s m K (fun x => b+a*x)) (Q*(2*p-1)) ≤ 0)
    (hx : ∀ t, Measurable[F t] (X t))
    (ind : ∀ t : ℝ, 0 ≤ t → t < Q → ∀ B : Set Ω, MeasurableSet[F t] B →
      IndepSet B {w | X Q w ≤ X t w} μ)
    (med : ∀ t : ℝ, 0 ≤ t → t < Q → 1/2 ≤ μ.real {w | X Q w ≤ X t w})
    (tail : μ.real {w | X Q w ≤ R} = 1-p)
    (ht : Measurable τ) (hi : Integrable τ μ)
    (hn : ∀ᵐ w ∂μ, 0 ≤ τ w) (hb : ∀ᵐ w ∂μ, τ w ≤ Q)
    (contact : 0 < q → ∀ᵐ w ∂μ, τ w < Q →
      ContinuousAt (fun t => X t w) (τ w) ∧ X (τ w) w < R) :
    q ≤ ∫ w, τ w ∂μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    exact integral_nonneg_of_ae hn
  have he := early_probability hx ind med ht hn (contact h)
  rw [tail] at he
  exact (optimizer_below_test hs hm.le h hu (opt h) sign).trans
    (quantity_from_probability hQ.le ht hi hn hb he)

end IA
