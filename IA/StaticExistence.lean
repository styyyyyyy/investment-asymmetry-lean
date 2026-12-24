import IA.GaussianChoice

/-! Theorem 1 for the Gaussian posterior-mean representation.  We minimize
positive loss.  The discontinuity of the fixed fee is treated separately.
a = γRc, b = γRF. The common positive wealth factor cancels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace IA

def stdLaw := gaussianReal 0 1
instance stdLaw_probability : IsProbabilityMeasure stdLaw := by
  unfold stdLaw
  infer_instance

def exposure (s q : ℝ) := Real.sqrt (s - variance s (max q 0))
def kernelLoss (s m q z : ℝ) :=
  Real.exp (-((max (m + exposure s q*z) 0)^2/(2*variance s (max q 0))))
def avgLoss (s m q : ℝ) := ∫ z, kernelLoss s m q z ∂stdLaw
def paidLoss (s m a b q : ℝ) := Real.exp (b+a*q)*avgLoss s m q
def totalLoss (s m a b q : ℝ) :=
  if q = 0 then avgLoss s m 0 else paidLoss s m a b q

theorem kernel_bound {s : ℝ} (hs : 0 < s) (m q z : ℝ) :
    ‖kernelLoss s m q z‖ ≤ 1 := by
  have hv := variance_pos hs (le_max_right q 0)
  unfold kernelLoss
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

theorem kernel_measurable (s m q : ℝ) :
    AEStronglyMeasurable (kernelLoss s m q) stdLaw := by
  have hc : Continuous (kernelLoss s m q) := by
    unfold kernelLoss
    fun_prop
  exact hc.aestronglyMeasurable

theorem avgLoss_continuous {s : ℝ} (hs : 0 < s) (m : ℝ) :
    Continuous (avgLoss s m) := by
  have hv : Continuous (fun q : ℝ => variance s (max q 0)) := by
    unfold variance
    apply continuous_const.div
    · fun_prop
    · intro q
      have hq := le_max_right q (0:ℝ)
      positivity
  have he : Continuous (exposure s) :=
    ((show Continuous (fun _ : ℝ => s) from continuous_const).sub hv).sqrt
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto (fun x => ∫ z, kernelLoss s m x z ∂stdLaw) (𝓝 q)
    (𝓝 (∫ z, kernelLoss s m q z ∂stdLaw))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall (kernel_measurable s m)
  · exact Eventually.of_forall (fun x => Eventually.of_forall (kernel_bound hs m x))
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    have hd : Continuous (fun x : ℝ => kernelLoss s m x z) := by
      unfold kernelLoss
      apply Continuous.rexp
      apply Continuous.neg
      apply Continuous.div
      · fun_prop
      · exact continuous_const.mul hv
      · intro x
        exact (mul_pos (by norm_num : (0:ℝ) < 2)
          (variance_pos hs (le_max_right x 0))).ne'
    exact hd.continuousAt

theorem avgLoss_zero (s m : ℝ) :
    avgLoss s m 0 = Real.exp (-((max m 0)^2/(2*s))) := by
  simp [avgLoss, kernelLoss, exposure, variance]

theorem std_left_positive (r : ℝ) : 0 < stdLaw.real (Iio r) := by
  have h : stdLaw (Iio r) ≠ 0 := by
    intro he
    have hz : volume (Iio r) = 0 :=
      gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:NNReal) ≠ 0) he
    rw [Real.volume_Iio] at hz
    exact ENNReal.top_ne_zero hz
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

/-- A single left-tail event works for all q ≥ 1. -/
theorem avgLoss_floor {s : ℝ} (hs : 0 < s) (m : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ q : ℝ, 1 ≤ q → p ≤ avgLoss s m q := by
  have h1 : 0 < exposure s 1 := by
    unfold exposure
    rw [max_eq_left zero_le_one, variance_split hs zero_le_one]
    positivity
  let r := -(max m 0)/exposure s 1
  have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) h1.le
  refine ⟨_,std_left_positive r,?_⟩
  intro q hq
  have h0 := zero_le_one.trans hq
  have hq1 : exposure s 1 ≤ exposure s q := by
    unfold exposure
    rw [max_eq_left h0, max_eq_left zero_le_one]
    apply Real.sqrt_le_sqrt
    apply sub_le_sub_left
    unfold variance
    exact div_le_div_of_nonneg_left hs.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hs.le))
  have hi : Integrable (kernelLoss s m q) stdLaw :=
    (integrable_const (μ := stdLaw) (1:ℝ)).mono' (kernel_measurable s m q)
      (Eventually.of_forall (kernel_bound hs m q))
  have h := (integrable_const (μ := stdLaw) (1:ℝ)).indicator
    (show MeasurableSet (Iio r) from measurableSet_Iio)
  have hb : (∫ z, (Iio r).indicator (fun _ => (1:ℝ)) z ∂stdLaw) ≤ avgLoss s m q := by
    apply integral_mono h hi
    intro z
    by_cases hz : z ∈ Iio r
    · rw [indicator_of_mem hz]
      have hz' : z ≤ r := (mem_Iio.mp hz).le
      have he := (le_div_iff₀ h1).mp hz'
      have hn : m + exposure s q*z ≤ 0 := by
        linarith [mul_le_mul_of_nonpos_right hq1 (hz'.trans hr), le_max_left m (0:ℝ)]
      simp [kernelLoss, max_eq_right hn]
    · rw [indicator_of_notMem hz]
      exact (Real.exp_pos _).le
  rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb

theorem paidLoss_eventual {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (m : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ q, B < q → avgLoss s m 0 < paidLoss s m a b q := by
  obtain ⟨p,hp,hl⟩ := avgLoss_floor hs m
  let B := max 1 (avgLoss s m 0 / p / a)
  refine ⟨B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro q hq
  have h1 : 1 ≤ q := (le_max_left _ _).trans hq.le
  have h2 := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hq)
  have h3 : avgLoss s m 0 / p < Real.exp (b+a*q) := by
    linarith [Real.add_one_le_exp (b+a*q)]
  exact ((div_lt_iff₀ hp).mp h3).trans_le
    (mul_le_mul_of_nonneg_left (hl q h1) (Real.exp_pos _).le)

/-- The chosen quantity is the least global minimizer on the half-line,
including ties at entry. No compactness, continuity or tail premise. -/
theorem least_static_quantity {s a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 ≤ b) (m : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧
    (∀ t : ℝ, 0 ≤ t → totalLoss s m a b q ≤ totalLoss s m a b t) ∧
    (∀ t : ℝ, 0 ≤ t → totalLoss s m a b t ≤ totalLoss s m a b q → q ≤ t) := by
  obtain ⟨B,hB,tail⟩ := paidLoss_eventual hs ha hb m
  let L := paidLoss s m a b
  have hc : Continuous L :=
    (show Continuous (fun x : ℝ => Real.exp (b+a*x)) by fun_prop).mul
      (avgLoss_continuous hs m)
  have hzero : avgLoss s m 0 ≤ L 0 := by
    simp only [L,paidLoss,mul_zero,add_zero,avgLoss_zero]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr hb)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hB.le)
    hc.continuousOn
  by_cases h : avgLoss s m 0 ≤ L x
  · refine ⟨0,le_rfl,?_,fun _ ht _ => ht⟩
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact le_rfl
    rw [totalLoss, if_pos rfl, totalLoss, if_neg ht0]
    rcases le_or_gt t B with htB | htB
    · exact h.trans (hmin ⟨ht,htB⟩)
    · exact (tail t htB).le
  let S := Icc 0 B ∩ {t | L t = L x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨q,hq,hleast⟩ := hS.exists_isMinOn ⟨x,hx,rfl⟩
    (show ContinuousOn (fun t : ℝ => t) S from continuous_id.continuousOn)
  have he : L q = L x := hq.2
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz] at he
    exact h (hzero.trans_eq he)
  have eq : totalLoss s m a b q = L x := by
    rw [totalLoss,if_neg hq0]
    exact he
  have hg := lt_of_not_ge h
  refine ⟨q,hq.1.1,?_,?_⟩
  · intro t ht
    rw [eq,totalLoss]
    split
    · exact hg.le
    · rcases le_or_gt t B with htB | htB
      · exact hmin ⟨ht,htB⟩
      · exact (hg.trans (tail t htB)).le
  · intro t ht heq
    rw [eq,totalLoss] at heq
    split at heq
    · exact (h heq).elim
    · rcases le_or_gt t B with htB | htB
      · have hl : L x ≤ L t := hmin ⟨ht,htB⟩
        exact hleast (show t ∈ S from ⟨⟨ht,htB⟩,le_antisymm heq hl⟩)
      · exact hq.1.2.trans htB.le

end IA
