import IA.PriorMean

/-! Dynamic programming for post-entry stopping, in normalized loss units.
The state is the current posterior variance s and the excess mean m = x - R.
Stopping gives the loss ell s m. Waiting for δ units multiplies the loss by
exp(aδ) and moves the state by the Gaussian transition. The minimal loss with
n possible waits is `gridLoss a δ n s m`. This file is about functions only. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IA

def ell (s m : ℝ) : ℝ := Real.exp (-((max m 0)^2/(2*s)))

theorem ell_pos (s m : ℝ) : 0 < ell s m := Real.exp_pos _

theorem ell_le_one {s : ℝ} (hs : 0 < s) (m : ℝ) : ell s m ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem ell_low {s m : ℝ} (hm : m ≤ 0) : ell s m = 1 := by
  simp [ell,max_eq_right hm]

theorem ell_high {s m : ℝ} (hm : 0 ≤ m) : ell s m = weight s m := by
  rw [ell,weight,max_eq_left hm,neg_div]

theorem ell_avgLoss (s m : ℝ) : avgLoss s m 0 = ell s m := avgLoss_zero s m

theorem ell_antitone {s : ℝ} (hs : 0 < s) : Antitone (ell s) := by
  intro m n h
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2

/-- One wait of length δ followed by the loss function f. -/
def stepLoss (a δ : ℝ) (f : ℝ → ℝ → ℝ) (s m : ℝ) : ℝ :=
  Real.exp (a*δ) * ∫ z, f (variance s δ) (m+exposure s δ*z) ∂stdLaw

def gridLoss (a δ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => ell
  | n+1 => fun s m => min (ell s m) (stepLoss a δ (gridLoss a δ n) s m)

theorem step_ell {δ : ℝ} (hδ : 0 ≤ δ) (a s m : ℝ) :
    stepLoss a δ ell s m = waitLoss s m a δ := by
  simp only [stepLoss,waitLoss,avgLoss,kernelLoss,ell,max_eq_left hδ]

def goodState : Set (ℝ × ℝ) := {p | 0 < p.1}

theorem goodState_open : IsOpen goodState := isOpen_lt continuous_const continuous_fst

theorem ell_cont : ContinuousOn (fun p : ℝ × ℝ => ell p.1 p.2) goodState := by
  unfold ell
  apply ContinuousOn.rexp
  apply ContinuousOn.neg
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro p hp
  have : 0 < p.1 := hp
  positivity

/-- Properties preserved by the recursion. -/
structure LossClass (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) goodState
  nonneg : ∀ s m, 0 < s → 0 ≤ f s m
  le_one : ∀ s m, 0 < s → f s m ≤ 1
  anti : ∀ s, 0 < s → Antitone (f s)

namespace LossClass
variable {f : ℝ → ℝ → ℝ} (hf : LossClass f)
include hf

theorem cont_mean {s : ℝ} (hs : 0 < s) : Continuous (f s) := by
  have h : Continuous (fun m : ℝ => ((s,m) : ℝ × ℝ)) := by fun_prop
  exact hf.cont.comp_continuous h (fun _ => hs)

theorem integrable {s : ℝ} (hs : 0 < s) (m σ : ℝ) :
    Integrable (fun z => f s (m+σ*z)) stdLaw := by
  apply (integrable_const (μ := stdLaw) (1:ℝ)).mono'
  · exact ((hf.cont_mean hs).comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.nonneg s _ hs)]
    exact hf.le_one s _ hs

theorem step_nonneg {δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (a m : ℝ) :
    0 ≤ stepLoss a δ f s m :=
  mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ => hf.nonneg _ _ (variance_pos hs hδ))

theorem step_cont {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => stepLoss a δ f p.1 p.2) goodState := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hp' : 0 < p.1 := hp
  unfold stepLoss
  apply ContinuousAt.mul continuousAt_const
  have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 p, 0 < r.1 := goodState_open.mem_nhds hp
  have hvar : ContinuousAt (fun r : ℝ × ℝ => variance r.1 δ) p := by
    unfold variance
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    positivity
  have hexp : ContinuousAt (fun r : ℝ × ℝ => exposure r.1 δ) p := by
    unfold exposure
    rw [max_eq_left hδ]
    exact (continuousAt_fst.sub hvar).sqrt
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [hev] with r hr
    exact (hf.integrable (variance_pos hr hδ) r.2 (exposure r.1 δ)).aestronglyMeasurable
  · filter_upwards [hev] with r hr
    refine Eventually.of_forall fun z => ?_
    have hv := variance_pos hr hδ
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.nonneg _ _ hv)]
    exact hf.le_one _ _ hv
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    have h1 : ContinuousAt (fun r : ℝ × ℝ => (variance r.1 δ, r.2+exposure r.1 δ*z)) p :=
      hvar.prodMk (continuousAt_snd.add (hexp.mul continuousAt_const))
    have h2 : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2)
        (variance p.1 δ, p.2+exposure p.1 δ*z) :=
      hf.cont.continuousAt (goodState_open.mem_nhds (variance_pos hp' hδ))
    exact h2.comp (f := fun r : ℝ × ℝ => (variance r.1 δ, r.2+exposure r.1 δ*z)) h1

theorem step_anti {δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (a : ℝ) :
    Antitone (stepLoss a δ f s) := by
  intro m n h
  have hv := variance_pos hs hδ
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply integral_mono (hf.integrable hv _ _) (hf.integrable hv _ _)
  intro z
  exact hf.anti _ hv (by linarith)

end LossClass

theorem ell_class : LossClass ell :=
  ⟨ell_cont,fun s m _ => (ell_pos s m).le,fun _ m hs => ell_le_one hs m,
    fun _ hs => ell_antitone hs⟩

theorem gridLoss_class {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) (n : ℕ) : LossClass (gridLoss a δ n) := by
  induction n with
  | zero => exact ell_class
  | succ n ih =>
    refine ⟨?_,?_,?_,?_⟩
    · exact ContinuousOn.inf ell_cont (ih.step_cont hδ a)
    · exact fun s m hs => le_min (ell_pos s m).le (ih.step_nonneg hs hδ a m)
    · exact fun s m hs => (min_le_left _ _).trans (ell_le_one hs m)
    · exact fun s hs => (ell_antitone hs).min (ih.step_anti hs hδ a)

theorem gridLoss_le (a δ : ℝ) (n : ℕ) (s m : ℝ) : gridLoss a δ n s m ≤ ell s m := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

theorem stepLoss_mono {a c δ s : ℝ} {f g : ℝ → ℝ → ℝ} (hf : LossClass f) (hg : LossClass g)
    (hs : 0 < s) (hδ : 0 ≤ δ) (hac : a ≤ c) (h : ∀ v n, 0 < v → f v n ≤ g v n) (m : ℝ) :
    stepLoss a δ f s m ≤ stepLoss c δ g s m := by
  have hv := variance_pos hs hδ
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hac hδ)
  · exact integral_mono (hf.integrable hv _ _) (hg.integrable hv _ _) (fun z => h _ _ hv)
  · exact integral_nonneg fun _ => hf.nonneg _ _ hv
  · exact (Real.exp_pos _).le

/-- Higher sampling cost raises the minimal loss. -/
theorem gridLoss_cost {a c δ : ℝ} (hδ : 0 ≤ δ) (hac : a ≤ c) (n : ℕ) :
    ∀ s m, 0 < s → gridLoss a δ n s m ≤ gridLoss c δ n s m := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih =>
    intro s m hs
    exact min_le_min le_rfl
      (stepLoss_mono (gridLoss_class hδ a n) (gridLoss_class hδ c n) hs hδ hac ih m)

theorem grid_variance {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (k : ℕ) :
    variance (variance s (k*δ)) δ = variance s ((k+1:ℕ)*δ) := by
  rw [update hs (by positivity) hδ]
  congr 1
  push_cast
  ring

/-- Lower comparison. U is a subsolution of the recursion along the grid. -/
theorem gridLoss_lower {a δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (U : ℕ → ℝ → ℝ)
    (stop : ∀ k m, U k m ≤ Real.exp (a*(k*δ))*ell (variance s (k*δ)) m)
    (step : ∀ k m, U k m ≤ ∫ z, U (k+1) (m+exposure (variance s (k*δ)) δ*z) ∂stdLaw)
    (int : ∀ k m, Integrable
      (fun z => U (k+1) (m+exposure (variance s (k*δ)) δ*z)) stdLaw)
    (n : ℕ) : ∀ k m, U k m ≤ Real.exp (a*(k*δ))*gridLoss a δ n (variance s (k*δ)) m := by
  induction n with
  | zero => exact stop
  | succ n ih =>
    intro k m
    rw [gridLoss,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine le_min (stop k m) ((step k m).trans ?_)
    have hc := gridLoss_class hδ a n
    have hv : 0 < variance s ((k+1:ℕ)*δ) := variance_pos hs (by positivity)
    rw [stepLoss,grid_variance hs hδ k,← mul_assoc,← Real.exp_add]
    have he : a*(k*δ)+a*δ = a*((k+1:ℕ)*δ) := by push_cast; ring
    rw [he,← integral_const_mul]
    exact integral_mono (int k m) ((hc.integrable hv _ _).const_mul _) (fun z => ih (k+1) _)

/-- Upper comparison. U is a supersolution of the recursion on a grid of n steps:
at each state either stopping or waiting is covered. -/
theorem gridLoss_upper {a δ s : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (U : ℕ → ℝ → ℝ) (n : ℕ)
    (last : ∀ m, Real.exp (a*(n*δ))*ell (variance s (n*δ)) m ≤ U n m)
    (go : ∀ k m, k < n → Real.exp (a*(k*δ))*ell (variance s (k*δ)) m ≤ U k m ∨
      (Integrable (fun z => U (k+1) (m+exposure (variance s (k*δ)) δ*z)) stdLaw ∧
       ∫ z, U (k+1) (m+exposure (variance s (k*δ)) δ*z) ∂stdLaw ≤ U k m)) :
    ∀ j k m, k+j = n → Real.exp (a*(k*δ))*gridLoss a δ j (variance s (k*δ)) m ≤ U k m := by
  intro j
  induction j with
  | zero =>
    intro k m h
    have : k = n := by omega
    subst this
    exact last m
  | succ j ih =>
    intro k m h
    rw [gridLoss,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    rcases go k m (by omega) with h1 | ⟨hi,h1⟩
    · exact (min_le_left _ _).trans h1
    · refine (min_le_right _ _).trans (le_trans ?_ h1)
      have hc := gridLoss_class hδ a j
      have hv : 0 < variance s ((k+1:ℕ)*δ) := variance_pos hs (by positivity)
      rw [stepLoss,grid_variance hs hδ k,← mul_assoc,← Real.exp_add]
      have he : a*(k*δ)+a*δ = a*((k+1:ℕ)*δ) := by push_cast; ring
      rw [he,← integral_const_mul]
      exact integral_mono ((hc.integrable hv _ _).const_mul _) hi
        (fun z => ih (k+1) _ (by omega))

/-- Minimal post-entry loss over all grids. -/
def minLoss (a s m : ℝ) : ℝ := sInf {L | ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, L = gridLoss a δ n s m}

theorem minLoss_bdd {s : ℝ} (hs : 0 < s) (a m : ℝ) :
    BddBelow {L | ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, L = gridLoss a δ n s m} := by
  refine ⟨0,?_⟩
  rintro _ ⟨δ,hδ,n,rfl⟩
  exact (gridLoss_class hδ.le a n).nonneg s m hs

theorem minLoss_nonempty (a s m : ℝ) :
    {L | ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, L = gridLoss a δ n s m}.Nonempty :=
  ⟨_,1,one_pos,0,rfl⟩

theorem minLoss_le_grid {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (a m : ℝ) (n : ℕ) :
    minLoss a s m ≤ gridLoss a δ n s m := csInf_le (minLoss_bdd hs a m) ⟨δ,hδ,n,rfl⟩

theorem le_minLoss {s a m L : ℝ} (h : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, L ≤ gridLoss a δ n s m) :
    L ≤ minLoss a s m := by
  apply le_csInf (minLoss_nonempty a s m)
  rintro _ ⟨δ,hδ,n,rfl⟩
  exact h δ hδ n

theorem minLoss_nonneg {s : ℝ} (hs : 0 < s) (a m : ℝ) : 0 ≤ minLoss a s m :=
  le_minLoss (fun _ hδ n => (gridLoss_class hδ.le a n).nonneg s m hs)

theorem minLoss_le_ell {s : ℝ} (hs : 0 < s) (a m : ℝ) : minLoss a s m ≤ ell s m :=
  minLoss_le_grid hs one_pos a m 0

theorem minLoss_le_wait {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a m : ℝ) :
    minLoss a s m ≤ waitLoss s m a t := by
  refine (minLoss_le_grid hs ht a m 1).trans ((min_le_right _ _).trans ?_)
  exact (step_ell ht.le a s m).le

theorem minLoss_lt {s a m L : ℝ} (h : minLoss a s m < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, gridLoss a δ n s m < L := by
  obtain ⟨_,⟨δ,hδ,n,rfl⟩,h1⟩ := exists_lt_of_csInf_lt (minLoss_nonempty a s m) h
  exact ⟨δ,hδ,n,h1⟩

/-- Lemma OA.5. -/
theorem minLoss_antitone {s : ℝ} (hs : 0 < s) (a : ℝ) : Antitone (minLoss a s) := by
  intro m n h
  apply le_minLoss
  intro δ hδ k
  exact (minLoss_le_grid hs hδ a n k).trans ((gridLoss_class hδ.le a k).anti s hs h)

theorem minLoss_cost {s a c : ℝ} (hs : 0 < s) (hac : a ≤ c) (m : ℝ) :
    minLoss a s m ≤ minLoss c s m := by
  apply le_minLoss
  intro δ hδ n
  exact (minLoss_le_grid hs hδ a m n).trans (gridLoss_cost hδ.le hac n s m hs)

/-- The continuation region is open in (variance, mean). -/
theorem continuation_open (a : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ minLoss a p.1 p.2 < ell p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp,h⟩
  obtain ⟨δ,hδ,n,h1⟩ := minLoss_lt h
  have hg := (gridLoss_class hδ.le a n).cont.continuousAt (goodState_open.mem_nhds hp)
  have he := ell_cont.continuousAt (goodState_open.mem_nhds hp)
  filter_upwards [goodState_open.mem_nhds hp,hg.eventually_lt he h1] with r hr h2
  exact ⟨hr,(minLoss_le_grid hr hδ a r.2 n).trans_lt h2⟩

/-- Proposition 4(ii) at the level of the recursion. -/
theorem stop_after_horizon {s a : ℝ} (hs : 0 < s) (ha : s ≤ 2*a) (m : ℝ) :
    minLoss a s m = ell s m := by
  apply le_antisymm (minLoss_le_ell hs a m)
  apply le_minLoss
  intro δ hδ n
  have hv (k : ℕ) : 0 < variance s (k*δ) := variance_pos hs (by positivity)
  have hle (k : ℕ) : variance s (k*δ) ≤ 2*a := by
    refine le_trans ?_ ha
    unfold variance
    exact div_le_self hs.le (by have : 0 ≤ s*(k*δ) := by positivity
                                linarith)
  have h := gridLoss_lower hs hδ.le
    (fun k m => Real.exp (a*(k*δ))*ell (variance s (k*δ)) m)
    (fun _ _ => le_rfl) ?_ ?_ n 0 m
  · simpa [variance] using h
  · intro k m
    have h1 := one_step_after_cut (hv k) (hle k) hδ.le m
    have h2 : Real.exp (a*δ)*avgLoss (variance s (k*δ)) m δ =
        stepLoss a δ ell (variance s (k*δ)) m := (step_ell hδ.le _ _ _).symm
    rw [h2,stepLoss,grid_variance hs hδ.le k] at h1
    have he : a*((k+1:ℕ)*δ) = a*(k*δ)+a*δ := by push_cast; ring
    rw [integral_const_mul,he,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a*(k*δ))).le
  · intro k m
    exact (ell_class.integrable (hv (k+1)) _ _).const_mul _

/-- Proposition 4(i) for beliefs strictly above R. -/
theorem continue_above {s a m : ℝ} (hs : 0 < s) (ha : 2*a < s) (hm : 0 < m) :
    minLoss a s m < ell s m := by
  obtain ⟨t,ht,_,h⟩ := wait_before_cut hs ha hm 1 one_pos
  refine (minLoss_le_wait hs ht a m).trans_lt (h.trans_eq ?_)
  simp [waitLoss,ell_avgLoss]

end IA
