import IA.StaticExistence

/-! Differentiation of the actual normal CDF, including the cancellation
in H. No derivative of H, J or Φ is an input to this file. -/
noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology
namespace IA

def phi := gaussianPDFReal 0 1
def Phi (x : ℝ) := ∫ t in Iic x, phi t

theorem phi_cont : Continuous phi := by
  unfold phi
  rw [gaussianPDFReal_def]
  fun_prop

theorem Phi_deriv (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have he : Phi = fun y => (∫ t in (0:ℝ)..y, phi t) + Phi 0 := by
    funext y
    apply eq_add_of_sub_eq
    exact intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  have hd := intervalIntegral.integral_hasDerivAt_right (phi_cont.intervalIntegrable 0 x)
    phi_cont.stronglyMeasurable.stronglyMeasurableAtFilter phi_cont.continuousAt
  exact (show HasDerivAt (fun y => (∫ t in (0:ℝ)..y, phi t) + Phi 0)
    (phi x) x from hd.add_const (Phi 0)).congr_of_eventuallyEq (Eventually.of_forall (congrFun he))

theorem Phi_pos (x : ℝ) : 0 < Phi x := by
  have h : 0 < stdLaw.real (Iic x) :=
    lt_of_lt_of_le (std_left_positive x) (measureReal_mono Iio_subset_Iic_self)
  have hp : 0 < stdLaw (Iic x) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    change stdLaw (Iic x) = 0 at hz
    change 0 < (stdLaw (Iic x)).toReal at h
    rw [hz, ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  unfold stdLaw at hp
  rw [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:NNReal) ≠ 0)] at hp
  exact ENNReal.ofReal_pos.mp hp

def rootA (s q : ℝ) := Real.sqrt (1+s*q)
def zArg (s m q : ℝ) := (m/s)/Real.sqrt q
def dArg (s m q : ℝ) := -(rootA s q * zArg s m q)
def weight (s m : ℝ) := Real.exp (-(m^2)/(2*s))
def Jpart (s m q : ℝ) := weight s m * Phi (zArg s m q) / rootA s q
def Hpart (s m q : ℝ) := Phi (dArg s m q) + Jpart s m q

theorem root_pos {s q : ℝ} (hs : 0 < s) (hq : 0 < q) : 0 < rootA s q := by
  unfold rootA
  positivity

theorem root_sq {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (rootA s q)^2 = 1+s*q := Real.sq_sqrt (by positivity)

theorem root_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    HasDerivAt (rootA s) (s/(2*rootA s q)) q := by
  have ha : HasDerivAt (fun t => 1+s*t) s q := by
    simpa using ((hasDerivAt_id q).const_mul s).const_add 1
  exact ha.sqrt (show 1+s*q ≠ 0 by positivity)

theorem z_deriv {q : ℝ} (hq : 0 < q) (s m : ℝ) :
    HasDerivAt (zArg s m) (-(zArg s m q)/(2*q)) q := by
  have h : HasDerivAt Real.sqrt (1/(2*Real.sqrt q)) q :=
    (hasDerivAt_id q).sqrt hq.ne'
  have hp := Real.sqrt_pos.mpr hq
  convert (hasDerivAt_const q (m/s)).div h hp.ne' using 1
  unfold zArg
  generalize m/s = c
  field_simp
  all_goals linarith [congrArg (fun t : ℝ => c*t) (Real.sq_sqrt hq.le)]

theorem d_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    HasDerivAt (dArg s m) (zArg s m q/(2*q*rootA s q)) q := by
  have hp := root_pos hs hq
  convert ((root_deriv hs hq).mul (z_deriv hq s m)).neg using 1
  field_simp
  all_goals linarith [congrArg (fun t : ℝ => t*zArg s m q) (root_sq hs hq)]

theorem density_cancel {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    phi (dArg s m q) = weight s m * phi (zArg s m q) := by
  have hz : s*q*(zArg s m q)^2 = m^2/s := by
    unfold zArg
    rw [div_pow, Real.sq_sqrt hq.le]
    field_simp
  have hd : (dArg s m q)^2 = (zArg s m q)^2 + m^2/s := by
    rw [dArg,neg_sq,mul_pow,root_sq hs hq]
    linarith
  have he : -(dArg s m q)^2 / 2 = -(m^2)/(2*s) + -(zArg s m q)^2/2 := by
    rw [hd]
    ring
  unfold phi weight
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, he, Real.exp_add]
  ring

def densityTerm (s m q : ℝ) :=
  weight s m * phi (zArg s m q) * zArg s m q / (2*q*rootA s q)

theorem J_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    HasDerivAt (Jpart s m)
      (-variance s q * Jpart s m q/2 - densityTerm s m q) q := by
  have hp := root_pos hs hq
  have h := ((Phi_deriv _).comp q (z_deriv hq s m)).const_mul (weight s m)
  convert h.div (root_deriv hs hq) hp.ne' using 1
  simp only [Function.comp_apply, Jpart, densityTerm, variance]
  rw [← root_sq hs hq]
  field_simp
  all_goals ring

theorem H_deriv {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    HasDerivAt (Hpart s m) (-variance s q * Jpart s m q/2) q := by
  have h := (Phi_deriv _).comp q (d_deriv hs hq m)
  convert h.add (J_deriv hs hq m) using 1
  rw [density_cancel hs hq]
  unfold densityTerm
  ring

theorem normal_curvature_input {s q m : ℝ} (hs : 0 < s) (hq : 0 < q) (hm : 0 ≤ m) :
    deriv (Jpart s m) q ≤ -variance s q * Jpart s m q/2 := by
  rw [(J_deriv hs hq m).deriv]
  have hp := root_pos hs hq
  have hz : 0 ≤ zArg s m q := by unfold zArg; positivity
  have hf : 0 < phi (zArg s m q) := gaussianPDFReal_pos 0 1 _ one_ne_zero
  apply sub_le_self
  unfold densityTerm weight
  positivity

def closedGain (s m K : ℝ) (D : ℝ → ℝ) (t : ℝ) :=
  -Real.exp (D t) * Hpart s m t + K

theorem closed_marginal {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (m K : ℝ) {D : ℝ → ℝ} (hD : HasDerivAt D L q) :
    HasDerivAt (closedGain s m K D)
      (Real.exp (D q) * (variance s q * Jpart s m q/2 - L*Hpart s m q)) q := by
  convert ((hD.exp.neg.mul (H_deriv hs hq m)).add_const K) using 1
  simp only [Pi.neg_apply]
  ring

theorem quadratic_marginal {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m K b a : ℝ) :
    HasDerivAt (closedGain s m K (fun x => b+a*x^2))
      (Real.exp (b+a*q^2) * (variance s q * Jpart s m q/2 - 2*a*q*Hpart s m q)) q := by
  apply closed_marginal hs hq
  convert (((hasDerivAt_id q).pow 2).const_mul a).const_add b using 1
  norm_num
  all_goals ring

end IA
