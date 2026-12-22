import IA.Stopping

/-! Verification step for an optimal stopping argument.
The index i denotes an admissible rule, not a deterministic time. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IA

/-- On a discrete grid the stopped inequalities are library results.
The parameter N bounds both stopping times, including every sample point. -/
theorem grid_sampling {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration ℕ m} [SigmaFiniteFiltration μ F]
    {f : ℕ → Ω → ℝ} {σ τ : Ω → WithTop ℕ} {N : ℕ}
    (hf : Submartingale f F μ) (hσ : IsStoppingTime F σ)
    (hτ : IsStoppingTime F τ) (hle : σ ≤ τ) (hb : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    (∫ ω, stoppedValue f σ ω ∂μ) ≤ ∫ ω, stoppedValue f τ ω ∂μ :=
  hf.expected_stoppedValue_mono hσ hτ hle hb

/-- Finite-grid expectation inequalities extend by convergence of both integrals. -/
theorem sampling_limit {x y : ℕ → ℝ} {a b : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (le : ∀ n, x n ≤ y n) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy (Eventually.of_forall le)

/-- Stopped reward equality at first contact and the stopped supermartingale
upper bound give the exact maximum over all admissible rules. -/
theorem envelope_contact {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : ι → Ω → ℝ} {B : ℝ} {star : ι}
    (iy : ∀ i, Integrable (Y i) μ) (iz : ∀ i, Integrable (Z i) μ)
    (major : ∀ i, Y i ≤ᵐ[μ] Z i)
    (sampling : ∀ i, (∫ ω, Z i ω ∂μ) ≤ B)
    (touch : Y star =ᵐ[μ] Z star)
    (fair : (∫ ω, Z star ω ∂μ) = B) :
    (∫ ω, Y star ω ∂μ) = B ∧
    IsGreatest (range (fun i => ∫ ω, Y i ω ∂μ)) B := by
  have e : (∫ ω, Y star ω ∂μ) = B := (integral_congr_ae touch).trans fair
  refine ⟨e,⟨star,e⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (integral_mono_ae (iy i) (iz i) (major i)).trans (sampling i)

/-- Every optimizer contacts the envelope almost surely. -/
theorem optimal_contacts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : Ω → ℝ} {B : ℝ} (iy : Integrable Y μ) (iz : Integrable Z μ)
    (major : Y ≤ᵐ[μ] Z) (sampling : (∫ ω, Z ω ∂μ) ≤ B)
    (attain : (∫ ω, Y ω ∂μ) = B) : Y =ᵐ[μ] Z := by
  have hle := integral_mono_ae iy iz major
  have hn : ∀ᵐ ω ∂μ, 0 ≤ (Z-Y) ω := by
    filter_upwards [major] with ω h
    exact sub_nonneg.mpr h
  have he : (∫ ω, (Z-Y) ω ∂μ) = 0 := by
    change (∫ ω, Z ω - Y ω ∂μ) = 0
    rw [integral_sub iz iy]
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (iz.sub iy)).mp he
  filter_upwards [hz] with ω h
  exact (sub_eq_zero.mp (show Z ω - Y ω = 0 from h)).symm

/-- A separate way to verify first contact using a sequence approaching the supremum.
Here a n is expected reward at the nth rule and b n the envelope expectation
after taking the later of that rule and first contact. -/
theorem first_contact_limit {a b : ℕ → ℝ} {V y : ℝ}
    (near : Tendsto a atTop (𝓝 V))
    (error : Tendsto (fun n => b n - a n) atTop (𝓝 0))
    (upper : ∀ n, b n ≤ y) (feasible : y ≤ V) : y = V := by
  have hb : Tendsto b atTop (𝓝 V) := by
    simpa only [sub_add_cancel, zero_add] using error.add near
  exact le_antisymm feasible (le_of_tendsto hb (Eventually.of_forall upper))

end IA
