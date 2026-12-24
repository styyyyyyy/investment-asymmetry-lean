import IA.Model
import IA.Static

/-! Optimization under the full Gaussian law at a given posterior state.
The parameter m is the posterior excess mean. The constant K is wealth
net of information costs, in terminal units. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IA

def conditionalEU (m : ℝ) (s : NNReal) (γ K w : ℝ) : ℝ :=
  ∫ x : ℝ, -Real.exp (-γ*(K+w*x)) ∂gaussianReal m s

theorem gaussian_utility (m : ℝ) (s : NNReal) (γ K w : ℝ) :
    conditionalEU m s γ K w = -Real.exp (-γ*(K+ce m (γ*(s:ℝ)) w)) := by
  have hm : (∫ x : ℝ, Real.exp ((-γ*w)*x) ∂gaussianReal m s) =
      Real.exp (m*(-γ*w)+(s:ℝ)*(-γ*w)^2/2) :=
    congrFun (mgf_fun_id_gaussianReal (μ := m) (v := s)) (-γ*w)
  have e (x : ℝ) : -Real.exp (-γ*(K+w*x)) =
      -Real.exp (-γ*K) * Real.exp ((-γ*w)*x) := by
    rw [neg_mul (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  unfold conditionalEU
  simp_rw [e]
  rw [integral_const_mul, hm, neg_mul (Real.exp _), ← Real.exp_add]
  unfold ce
  congr 2
  ring

/-- Lemma 2 with the normal MGF reduction included. -/
theorem gaussian_decision (m : ℝ) (s : NNReal) (γ K : ℝ)
    (hs : 0 < (s:ℝ)) (hγ : 0 < γ) :
    let w := holding m (γ*(s:ℝ))
    0 ≤ w ∧ (∀ u : ℝ, 0 ≤ u → u ≠ w →
      conditionalEU m s γ K u < conditionalEU m s γ K w) ∧
    conditionalEU m s γ K w =
      -Real.exp (-γ*K) * Real.exp (-((max m 0)^2/(2*(s:ℝ)))) := by
  intro w
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · intro u hu hne
    rw [gaussian_utility, gaussian_utility]
    exact conditional_optimum hγ hs hu hne K
  · rw [gaussian_utility, neg_mul (Real.exp _), ← Real.exp_add,
      ← optimal_exponent hγ hs m]
    unfold w
    congr 2
    ring

/-- Square completion in Bayes' rule for a drift signal with time q. -/
theorem posterior_square {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (x m z : ℝ) :
    (x-m)^2/s + (z-q*x)^2/q =
      (x-variance s q*(m/s+z))^2/variance s q + (z-q*m)^2/(q*(1+s*q)) := by
  have hp : 0 < 1+s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

/-- Covariance with every earlier signal, after factoring the common time.
This identity alone does not establish joint Gaussianity. -/
theorem residual_covariance {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (t : ℝ) :
    s*t - variance s q*(q*t*s+t) = 0 := by
  have hp : 0 < 1+s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

/-- Cross-covariance of the posterior innovations at dates u ≤ t,
using the earlier time as the covariance of the Brownian observations. -/
theorem posterior_covariance {s u t : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (ht : u ≤ t) :
    variance s u * variance s t * (u*t*s+u) = s-variance s u := by
  have ht0 := hu.trans ht
  have hp : 0 < 1+s*u := by positivity
  have hp' : 0 < 1+s*t := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem increment_clock {s q t : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    variance s q - variance s (q+t) = variance s q * variance s (q+t) * t := by
  rw [← update hs hq ht, variance_split (variance_pos hs hq) ht]
  unfold variance
  ring

/-- Contrary to a weak derivative test, this is strict for every pair
of risk aversions whenever the gain at the larger one is positive. -/
theorem risk_pair {R κ C γ δ H₀ H : ℝ} (hr : 0 < R) (hκ : 0 ≤ κ)
    (hc : 0 < C) (hh : 0 < H) (hd : γ < δ)
    (hp : 0 < gain (δ*R*κ) (δ*R*C) H₀ H) :
    gain (δ*R*κ) (δ*R*C) H₀ H < gain (γ*R*κ) (γ*R*C) H₀ H := by
  have hdR := mul_lt_mul_of_pos_right hd hr
  have hk := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdR.le hκ))
  have he := mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hdR hc)) hh
  have hpos := sub_pos.mpr (gain_positive _ _ _ _ |>.mp hp)
  unfold gain
  exact (mul_le_mul_of_nonneg_right hk hpos.le).trans_lt
    (mul_lt_mul_of_pos_left (sub_lt_sub_left he H₀) (Real.exp_pos _))

end IA
