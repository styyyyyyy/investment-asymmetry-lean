import IA.Envelope

/-! Optimal stopping on an arbitrary finite grid in a filtered probability space.
A rule D n t is the exercise event at time t with n+1 steps left.
At zero remaining steps exercise is compulsory. The realized payoff follows
the first exercise decision, including the terminal fallback. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace IA

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
variable (μ : Measure Ω) (F : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ)

def gridValue : ℕ → ℕ → Ω → ℝ
  | 0, t => Y t
  | n+1, t => fun w => max (Y t w) (μ[gridValue n (t+1) | F t] w)

def gridContact (n t : ℕ) :=
  {w | μ[gridValue μ F Y n (t+1) | F t] w ≤ Y t w}

def realized (D : ℕ → ℕ → Set Ω) : ℕ → ℕ → Ω → ℝ
  | 0, t => Y t
  | n+1, t => (D n t).indicator (Y t) + (D n t)ᶜ.indicator (realized D n (t+1))

variable {μ F Y}

theorem grid_touch (μ : Measure Ω) (F : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ)
    (n t : ℕ) (w : Ω) :
    w ∈ gridContact μ F Y n t ↔ gridValue μ F Y (n+1) t w = Y t w := by
  simp only [gridValue,max_eq_left_iff,gridContact,mem_setOf_eq]

theorem contact_adapted (μ : Measure Ω) (hy : ∀ t, Measurable[F t] (Y t)) (n t : ℕ) :
    MeasurableSet[F t] (gridContact μ F Y n t) := by
  have hm : Measurable[F t] (μ[gridValue μ F Y n (t+1) | F t]) :=
    stronglyMeasurable_condExp.measurable
  exact measurableSet_le hm (hy t)

theorem grid_integrable (F : Filtration ℕ m₀) (hi : ∀ t, Integrable (Y t) μ)
    (n t : ℕ) : Integrable (gridValue μ F Y n t) μ := by
  cases n with
  | zero => exact hi t
  | succ n =>
    rw [gridValue]
    have ih : Integrable (μ[gridValue μ F Y n (t+1) | F t]) μ := integrable_condExp
    exact (hi t).sup ih

theorem realized_integrable {D : ℕ → ℕ → Set Ω} (hi : ∀ t, Integrable (Y t) μ)
    (hd : ∀ n t, MeasurableSet[F t] (D n t)) (n t : ℕ) :
    Integrable (realized Y D n t) μ := by
  induction n generalizing t with
  | zero => exact hi t
  | succ n ih =>
    have hs : MeasurableSet (D n t) := F.le t _ (hd n t)
    rw [realized]
    exact ((hi t).indicator hs).add ((ih (t+1)).indicator hs.compl)

theorem split_reward {D : ℕ → ℕ → Set Ω} (hi : ∀ t, Integrable (Y t) μ)
    (hd : ∀ n t, MeasurableSet[F t] (D n t)) (n t : ℕ) (A : Set Ω) :
    (∫ w in A, realized Y D (n+1) t w ∂μ) =
      (∫ w in A ∩ D n t, Y t w ∂μ) +
      ∫ w in A \ D n t, realized Y D n (t+1) w ∂μ := by
  have hs : MeasurableSet (D n t) := F.le t _ (hd n t)
  have h1 := ((hi t).indicator hs).integrableOn (s := A)
  have h2 := ((realized_integrable hi hd n (t+1)).indicator hs.compl).integrableOn (s := A)
  simp only [realized,Pi.add_apply]
  rw [integral_add h1 h2, setIntegral_indicator hs, setIntegral_indicator hs.compl]
  all_goals rfl

variable [IsProbabilityMeasure μ]

/-- The Snell bound on every current information event. -/
theorem grid_dominates {D : ℕ → ℕ → Set Ω} (hi : ∀ t, Integrable (Y t) μ)
    (hd : ∀ n t, MeasurableSet[F t] (D n t)) (n t : ℕ)
    {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫ w in A, realized Y D n t w ∂μ) ≤ ∫ w in A, gridValue μ F Y n t w ∂μ := by
  induction n generalizing t A with
  | zero => simp only [realized,gridValue,le_refl]
  | succ n ih =>
    have hs : MeasurableSet (D n t) := F.le t _ (hd n t)
    have ha : MeasurableSet[F t] (A \ D n t) := hA.diff (hd n t)
    have hn := grid_integrable F hi n (t+1)
    have hv := grid_integrable F hi (n+1) t
    rw [split_reward hi hd, ← integral_inter_add_diff hs (hv.integrableOn (s := A))]
    apply add_le_add
    · apply integral_mono (hi t).integrableOn hv.integrableOn
      intro w
      rw [gridValue]
      exact le_max_left _ _
    · refine (ih (t+1) (F.mono (Nat.le_succ t) _ ha)).trans ?_
      rw [← setIntegral_condExp (F.le t) hn ha]
      apply integral_mono integrable_condExp.integrableOn hv.integrableOn
      intro w
      rw [gridValue]
      exact le_max_right _ _

/-- The first exercise time when reward meets value attains that bound. -/
theorem grid_attains (hy : ∀ t, Measurable[F t] (Y t)) (hi : ∀ t, Integrable (Y t) μ)
    (n t : ℕ) {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫ w in A, realized Y (gridContact μ F Y) n t w ∂μ) =
    ∫ w in A, gridValue μ F Y n t w ∂μ := by
  induction n generalizing t A with
  | zero => simp only [realized,gridValue]
  | succ n ih =>
    have hd := contact_adapted μ hy
    have hs : MeasurableSet (gridContact μ F Y n t) := F.le t _ (hd n t)
    have ha : MeasurableSet[F t] (A \ gridContact μ F Y n t) := hA.diff (hd n t)
    have hn := grid_integrable F hi n (t+1)
    have hv := grid_integrable F hi (n+1) t
    rw [split_reward hi hd, ← integral_inter_add_diff hs (hv.integrableOn (s := A))]
    apply congrArg₂ (· + ·)
    · apply setIntegral_congr_fun ((show MeasurableSet A from F.le t _ hA).inter hs)
      intro w hw
      exact ((grid_touch μ F Y n t w).mp hw.2).symm
    · rw [ih (t+1) (F.mono (Nat.le_succ t) _ ha), ← setIntegral_condExp (F.le t) hn ha]
      apply setIntegral_congr_fun (show MeasurableSet (A \ gridContact μ F Y n t)
        from F.le t _ ha)
      intro w hw
      have hc : ¬ μ[gridValue μ F Y n (t+1) | F t] w ≤ Y t w := hw.2
      rw [gridValue]
      exact (max_eq_right (lt_of_not_ge hc).le).symm

theorem optimal_grid_policy (hy : ∀ t, Measurable[F t] (Y t)) (hi : ∀ t, Integrable (Y t) μ)
    {D : ℕ → ℕ → Set Ω} (hd : ∀ n t, MeasurableSet[F t] (D n t)) (n t : ℕ) :
    (∫ w, realized Y D n t w ∂μ) ≤ ∫ w, realized Y (gridContact μ F Y) n t w ∂μ := by
  have ha : MeasurableSet[F t] (univ : Set Ω) := MeasurableSet.univ
  simpa only [setIntegral_univ] using
    (grid_dominates hi hd n t ha).trans_eq (grid_attains hy hi n t ha).symm

end IA
