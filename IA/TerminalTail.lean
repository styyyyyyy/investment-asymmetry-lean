import IA.Comparison

/-! Theorem 5(ii) via the conditional terminal tail.
This proof needs a Gaussian transition at the stopping time, not a formula
for the probability of ever crossing the threshold. -/
noncomputable section
open MeasureTheory Set
namespace IA

theorem early_tail_point {Q t p : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (early : t < Q → 1/2 ≤ p) :
    Q - 2*Q*p ≤ t := by
  rcases lt_or_ge t Q with h | h
  · linarith [mul_le_mul_of_nonneg_left (early h) hQ]
  · linarith [mul_nonneg hQ hp]

theorem normal_half {Φ : ℝ → ℝ} {R x u : ℝ}
    (mono : Monotone Φ) (median : Φ 0 = 1/2) (hx : x ≤ R) (hu : 0 ≤ u) :
    1/2 ≤ Φ ((R-x)/u) := by
  rw [← median]
  exact mono (div_nonneg (sub_nonneg.mpr hx) hu)

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- f is the indicator of an adverse terminal belief. m is the stopped sigma algebra.
The integration step uses Mathlib's conditional expectation theorem. -/
theorem terminal_lower {Q : ℝ} {τ f : Ω → ℝ} {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hQ : 0 ≤ Q) (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω)
    (half : ∀ᵐ ω ∂μ, τ ω < Q → 1/2 ≤ μ[f | m] ω) :
    Q - 2*Q*(∫ ω, f ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
  have ip : Integrable (μ[f | m]) μ := integrable_condExp
  have he : (∫ ω, Q - 2*Q*μ[f | m] ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
    apply integral_mono_ae ((integrable_const Q).sub (ip.const_mul (2*Q))) hi
    filter_upwards [hn,hp,half] with ω h1 h2 h3
    exact early_tail_point hQ h1 h2 h3
  rw [integral_sub (integrable_const Q) (ip.const_mul (2*Q)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_condExp hm] at he
  exact he

/-- q is the static optimizer. The Gaussian conditional law and contact property
are used only in the positive-entry branch. u is the remaining standard deviation. -/
theorem comparison_from_terminal {Q q p R : ℝ} {τ X u f : Ω → ℝ}
    {m : MeasurableSpace Ω} {Φ d : ℝ → ℝ}
    (hm : m ≤ m₀) (hQ : 0 ≤ Q) (hq : 0 ≤ q)
    (hi : Integrable τ μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω)
    (law : ∀ᵐ ω ∂μ, τ ω < Q →
      μ[f | m] ω = Φ ((R-X ω)/u ω) ∧ 0 < u ω)
    (mono : Monotone Φ) (median : Φ 0 = 1/2)
    (tail : (∫ ω, f ω ∂μ) = 1-p)
    (contact : 0 < q → ∀ᵐ ω ∂μ, τ ω < Q → X ω ≤ R)
    (hd : StrictAntiOn d (Ioi 0)) (foc : 0 < q → d q = 0)
    (hb : 0 < Q*(2*p-1)) (sign : d (Q*(2*p-1)) ≤ 0) :
    q ≤ ∫ ω, τ ω ∂μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    exact integral_nonneg_of_ae hn
  · have half : ∀ᵐ ω ∂μ, τ ω < Q → 1/2 ≤ μ[f | m] ω := by
      filter_upwards [law,contact h] with ω hl hc
      intro he
      obtain ⟨hval,hu⟩ := hl he
      rw [hval]
      exact normal_half mono median (hc he) hu.le
    have hbound := terminal_lower (Ω := Ω) (m₀ := m₀) (μ := μ) (m := m)
      (τ := τ) (f := f) (Q := Q) hm hQ hi hn hp half
    rw [tail] at hbound
    linarith [static_cut hd h hb (foc h) sign]

end
end IA
