import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Martingale.OptionalStopping

/-! Gaussian updating, the conditional investment objective and the two caps. -/
noncomputable section
namespace IA

def variance (s q : ℝ) : ℝ := s / (1 + s*q)

theorem variance_pos {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    0 < variance s q := by
  unfold variance
  positivity

theorem variance_split {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    s - variance s q = s^2*q/(1+s*q) := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem precision {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    1 / variance s q = 1/s + q := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp


theorem update {s q t : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    variance (variance s q) t = variance s (q+t) := by
  have h : 0 < 1 + s*q := by positivity
  have k : 0 < 1 + s*(q+t) := by positivity
  have l : 0 < 1 + s/(1+s*q)*t := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem linear_filter {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (x z : ℝ) :
    x + variance s q * (z-x*q) = variance s q * (x/s+z) := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem predictive {s p b σ : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hσ : 0 < σ) :
    variance s (b^2*p/σ^2) = σ^2*s/(σ^2+b^2*s*p) := by
  have h : 0 < σ^2+b^2*s*p := by positivity
  have k : 0 < 1+s*(b^2*p/σ^2) := by positivity
  unfold variance
  field_simp


theorem gaussian_square {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (y m : ℝ) :
    (y-m)^2/v + y^2/s =
      m^2/(s+v) + (y-m*s/(s+v))^2/(s*v/(s+v)) := by
  have h : 0 < s+v := by positivity
  field_simp
  all_goals ring

/-- m is posterior excess mean, a = γ s. -/
def ce (m a w : ℝ) : ℝ := m*w - a*w^2/2

def holding (m a : ℝ) : ℝ := max (m/a) 0

theorem ce_gap {a : ℝ} (ha : 0 < a) (m w : ℝ) :
    ce m a (m/a) - ce m a w = a*(w-m/a)^2/2 := by
  unfold ce
  field_simp
  all_goals ring

theorem holding_unique {m a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hne : w ≠ holding m a) : ce m a w < ce m a (holding m a) := by
  unfold holding at hne ⊢
  rcases le_total 0 (m/a) with h | h
  · rw [max_eq_left h] at hne ⊢
    have hp := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith [ce_gap ha m w]
  · rw [max_eq_right h] at hne ⊢
    have hm : m ≤ 0 := by simpa using (div_le_iff₀ ha).mp h
    have hp := mul_pos ha (sq_pos_of_ne_zero hne)
    unfold ce
    linarith [mul_nonpos_of_nonpos_of_nonneg hm hw]

theorem conditional_optimum {m γ s w : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hw : 0 ≤ w) (hne : w ≠ holding m (γ*s)) (K : ℝ) :
    -Real.exp (-γ*(K + ce m (γ*s) w)) <
    -Real.exp (-γ*(K + ce m (γ*s) (holding m (γ*s)))) := by
  apply neg_lt_neg
  apply Real.exp_lt_exp.mpr
  apply mul_lt_mul_of_neg_left _ (neg_lt_zero.mpr hγ)
  linarith [holding_unique (mul_pos hγ hs) hw hne]

theorem optimal_exponent {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) (m : ℝ) :
    γ * ce m (γ*s) (holding m (γ*s)) = (max m 0)^2/(2*s) := by
  unfold holding ce
  rcases le_total 0 m with h | h
  · rw [max_eq_left h, max_eq_left (div_nonneg h (mul_pos hγ hs).le)]
    field_simp
    all_goals ring
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (mul_pos hγ hs).le)]
    ring

theorem binary_threshold {W : ℝ} (hW : 0 < W) (m a : ℝ) :
    0 < ce m a W ↔ a*W/2 < m := by
  unfold ce
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn hW.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hW]

theorem capped_hinges {a W : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (m : ℝ) :
    min W (holding m a) = (max m 0 - max (m-a*W) 0)/a := by
  unfold holding
  have h := mul_nonneg ha.le hW
  rcases le_total m 0 with hm | hm
  · have hma := div_nonpos_of_nonpos_of_nonneg hm ha.le
    rw [max_eq_right hma, min_eq_right hW, max_eq_right hm,
      max_eq_right (show m-a*W ≤ 0 by linarith)]
    simp
  · rw [max_eq_left hm, max_eq_left (div_nonneg hm ha.le)]
    rcases le_total m (a*W) with hl | hl
    · rw [min_eq_right ((div_le_iff₀ ha).mpr (by linarith)),
        max_eq_right (sub_nonpos.mpr hl), sub_zero]
    · rw [min_eq_left ((le_div_iff₀ ha).mpr (by linarith)),
        max_eq_left (sub_nonneg.mpr hl)]
      field_simp
      all_goals ring

theorem delay {ρ : ℝ} (hρ : 0 < ρ) (c d t : ℝ) :
    c*(ρ*t)+d*t = (c+d/ρ)*(ρ*t) := by
  field_simp


end IA
