import IA.NormalCalculus

/-! Lemma 3. Join the normal-law integral used in static existence to
the closed formula used in differentiation. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace IA

theorem exposure_ratio {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    exposure s q = s*Real.sqrt q/rootA s q := by
  have hr := root_pos hs hq
  have ht : 0 ≤ s*Real.sqrt q/rootA s q := by positivity
  unfold exposure
  rw [max_eq_left hq.le,variance_split hs hq.le]
  have he : s^2*q/(1+s*q) = (s*Real.sqrt q/rootA s q)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hq.le,root_sq hs hq]
  rw [he, Real.sqrt_sq ht]

theorem split_point {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    0 < exposure s q ∧ m + exposure s q*dArg s m q = 0 := by
  have hr := root_pos hs hq
  have hq' := Real.sqrt_pos.mpr hq
  rw [exposure_ratio hs hq]
  refine ⟨by positivity,?_⟩
  unfold dArg zArg
  field_simp
  all_goals ring

theorem transformed_cut {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    rootA s q*dArg s m q + m*Real.sqrt q = -zArg s m q := by
  have h : s*q*zArg s m q = m*Real.sqrt q := by
    have hp := Real.sqrt_pos.mpr hq
    unfold zArg
    field_simp
    all_goals linarith [congrArg (fun t : ℝ => t*m) (Real.sq_sqrt hq.le)]
  unfold dArg
  linarith [congrArg (fun u => u*zArg s m q) (root_sq hs hq)]

theorem transformed_square {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m x : ℝ) :
    x^2 + (m + exposure s q*x)^2/variance s q =
    m^2/s + (rootA s q*x + m*Real.sqrt q)^2 := by
  have hr := root_pos hs hq
  have he : (m + exposure s q*x)^2/variance s q =
      (rootA s q*m+s*Real.sqrt q*x)^2/s := by
    rw [exposure_ratio hs hq,variance,← root_sq hs hq]
    field_simp
  rw [he]
  field_simp
  all_goals
    simp only [add_sq,mul_pow,root_sq hs hq,Real.sq_sqrt hq.le]
    ring

theorem tilted_density {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m x : ℝ)
    (hx : dArg s m q < x) :
    phi x * kernelLoss s m q x =
      weight s m * phi (rootA s q*x + m*Real.sqrt q) := by
  obtain ⟨hp,he⟩ := split_point hs hq m
  have hm : 0 ≤ m+exposure s q*x := by linarith [mul_lt_mul_of_pos_left hx hp]
  have h : -(x^2)/2 + -((m+exposure s q*x)^2/(2*variance s q)) =
      -(m^2)/(2*s) + -((rootA s q*x+m*Real.sqrt q)^2)/2 := by
    have eq := transformed_square hs hq m x
    have hv := variance_pos hs hq.le
    field_simp at eq ⊢
    all_goals linarith
  unfold kernelLoss weight phi
  rw [max_eq_left hm, max_eq_left hq.le, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, h, Real.exp_add]
  ring

theorem reflected_density (x : ℝ) : phi (-x) = phi x := by
  simp [phi,gaussianPDFReal_def]

theorem affine_tail (b d z : ℝ) (hz : d+b = -z) :
    (∫ x in Ioi d, phi (x+b)) = Phi z := by
  let f := (Iic z).indicator phi
  have h : (∫ x : ℝ, f (-(x+b))) = Phi z := by
    exact (integral_add_right_eq_self (μ := volume) (fun x => f (-x)) b).trans
      ((integral_neg_eq_self f volume).trans (integral_indicator measurableSet_Iic))
  rw [← h, ← integral_indicator (show MeasurableSet (Ioi d) from measurableSet_Ioi)]
  apply integral_congr_ae
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ d := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hn : -(x+b) ∉ Iic z := by rw [mem_Iic]; linarith
    rw [indicator_of_notMem (show x ∉ Ioi d from not_lt.mpr hlt.le)]
    exact (indicator_of_notMem hn phi).symm
  · have hy : -(x+b) ∈ Iic z := by rw [mem_Iic]; linarith
    unfold f
    rw [indicator_of_mem (mem_Ioi.mpr hgt),indicator_of_mem hy,reflected_density]

theorem avgLoss_closed {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (m : ℝ) :
    avgLoss s m q = Hpart s m q := by
  let f := fun x => phi x * kernelLoss s m q x
  have hi : Integrable f := by
    have hi' : Integrable phi := integrable_gaussianPDFReal 0 1
    have hc : Continuous f := by
      unfold f
      apply Continuous.mul phi_cont
      unfold kernelLoss
      fun_prop
    apply hi'.mono' hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    have hp : 0 ≤ phi x := gaussianPDFReal_nonneg 0 1 x
    unfold f
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (kernel_bound hs m q x)
  have h0 : avgLoss s m q = ∫ x, f x := by
    unfold avgLoss stdLaw
    exact integral_gaussianReal_eq_integral_smul (one_ne_zero : (1:NNReal) ≠ 0)
  have hleft : (∫ x in Iic (dArg s m q), f x) = Phi (dArg s m q) := by
    unfold Phi
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    obtain ⟨hp,he⟩ := split_point hs hq m
    have hm : m+exposure s q*x ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left (mem_Iic.mp hx) hp.le]
    simp [f,kernelLoss,max_eq_right hm]
  have hright : (∫ x in Ioi (dArg s m q), f x) = Jpart s m q := by
    have ht : (∫ x in Ioi (dArg s m q), f x) =
        ∫ x in Ioi (dArg s m q), weight s m * phi (rootA s q*x+m*Real.sqrt q) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun x hx => tilted_density hs hq m x hx
    rw [ht, integral_const_mul,integral_comp_mul_left_Ioi
      (fun y => phi (y+m*Real.sqrt q)) (dArg s m q) (root_pos hs hq)]
    rw [affine_tail _ _ _ (transformed_cut hs hq m), smul_eq_mul]
    unfold Jpart
    ring
  unfold Hpart
  rw [h0, ← intervalIntegral.integral_Iic_add_Ioi
    (hi.integrableOn (s := Iic (dArg s m q))) hi.integrableOn, hleft, hright]

end IA
