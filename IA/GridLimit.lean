import IA.GridSnell
import IA.OneStep

/-! Sampling and passage to the limit. All transition-law and
approximation premises are in the statements below. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace IA
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}

/-- Conditional Gaussian transition formula implies the post-horizon
supermartingale inequality, using the computed Gaussian integral. -/
theorem post_horizon_transition {A s m : Ω → ℝ} {a t : ℝ}
    {Z W : Ω → ℝ} {f : MeasurableSpace Ω} (ht : 0 ≤ t)
    (state : ∀ᵐ w ∂μ, 0 < A w ∧ 0 < s w ∧ s w ≤ 2*a)
    (now : ∀ᵐ w ∂μ, Z w = -A w*Real.exp (-((max (m w) 0)^2/(2*s w))))
    (transition : ∀ᵐ w ∂μ, μ[W | f] w =
      -A w*(Real.exp (a*t)*avgLoss (s w) (m w) t)) :
    μ[W | f] ≤ᵐ[μ] Z := by
  filter_upwards [state,now,transition] with w hw hn he
  rw [he,hn]
  exact mul_le_mul_of_nonpos_left (one_step_after_cut hw.2.1 hw.2.2 ht (m w))
    (neg_nonpos.mpr hw.1.le)

variable [IsProbabilityMeasure μ]

/-- Induct directly on remaining steps. No identification of the
discrete envelope with a continuous-time process is used here. -/
theorem grid_stop_now {D : ℕ → ℕ → Set Ω} (hi : ∀ t, Integrable (Y t) μ)
    (hd : ∀ n t, MeasurableSet[F t] (D n t))
    (hstep : ∀ t, μ[Y (t+1) | F t] ≤ᵐ[μ] Y t) (n t : ℕ)
    {A : Set Ω} (ha : MeasurableSet[F t] A) :
    (∫ w in A, realized Y D n t w ∂μ) ≤ ∫ w in A, Y t w ∂μ := by
  induction n generalizing t A with
  | zero => simp only [realized,le_refl]
  | succ n ih =>
    have hs : MeasurableSet (D n t) := F.le t _ (hd n t)
    have hb := ha.diff (hd n t)
    rw [split_reward hi hd, ← integral_inter_add_diff hs ((hi t).integrableOn (s := A))]
    apply add_le_add le_rfl
    refine (ih (t+1) (F.mono (Nat.le_succ t) _ hb)).trans ?_
    rw [← setIntegral_condExp (F.le t) (hi (t+1)) hb]
    exact integral_mono_ae integrable_condExp.integrableOn (hi t).integrableOn
      (ae_restrict_of_ae (hstep t))

/-- Each row is a different grid. The rule approximating the candidate
must be adapted on its own grid. The common bound can be random. -/
theorem sampled_stop_now
    {G : ℕ → Filtration ℕ m₀} {Yg : ℕ → ℕ → Ω → ℝ}
    {D : ℕ → ℕ → ℕ → Set Ω} {N : ℕ → ℕ} {Z U B : Ω → ℝ}
    (hi : ∀ k t, Integrable (Yg k t) μ)
    (hd : ∀ k n t, MeasurableSet[G k t] (D k n t))
    (hstep : ∀ k t, μ[Yg k (t+1) | G k t] ≤ᵐ[μ] Yg k t)
    (init : ∀ k, Yg k 0 = Z)
    (hb : Integrable B μ)
    (dom : ∀ k, ∀ᵐ w ∂μ, ‖realized (Yg k) (D k) (N k) 0 w‖ ≤ B w)
    (approx : ∀ᵐ w ∂μ, Tendsto (fun k => realized (Yg k) (D k) (N k) 0 w)
      atTop (𝓝 (U w))) :
    (∫ w, U w ∂μ) ≤ ∫ w, Z w ∂μ := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := U)
    (F := fun k => realized (Yg k) (D k) (N k) 0) B
    (fun k => (realized_integrable (hi k) (hd k) (N k) 0).aestronglyMeasurable)
    hb dom approx
  apply le_of_tendsto h
  refine Eventually.of_forall fun k => ?_
  have he := grid_stop_now (hi k) (hd k) (hstep k) (N k) 0
    (show MeasurableSet[G k 0] (univ : Set Ω) from MeasurableSet.univ)
  simpa only [setIntegral_univ,init] using he

end IA
