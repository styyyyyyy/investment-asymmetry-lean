import IA.TruncatedNormal
import IA.CurvatureProof

/-! Gaussian transition test at any post-entry state. The continuation
argument for strictly positive excess belief uses a deterministic wait.
The state with zero excess belief requires an adaptive exit rule. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace IA

def waitLoss (s m a t : ℝ) := Real.exp (a*t)*avgLoss s m t
def waitSlope (s m a t : ℝ) :=
  Real.exp (a*t)*(a*avgLoss s m t-variance s t*Jpart s m t/2)

theorem wait_cont {s : ℝ} (hs : 0 < s) (m a : ℝ) :
    Continuous (waitLoss s m a) :=
  (show Continuous (fun x : ℝ => Real.exp (a*x)) by fun_prop).mul
    (avgLoss_continuous hs m)

theorem wait_deriv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (m a : ℝ) :
    HasDerivAt (waitLoss s m a) (waitSlope s m a t) t := by
  have h : HasDerivAt (avgLoss s m) (-variance s t*Jpart s m t/2) t := by
    apply (H_deriv hs ht m).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact avgLoss_closed hs hx m
  have ha : HasDerivAt (fun x => a*x) a t := by simpa using (hasDerivAt_id t).const_mul a
  convert ha.exp.mul h using 1
  unfold waitSlope
  ring

theorem wait_after_cut {s a : ℝ} (hs : 0 < s) (ha : s ≤ 2*a) (m : ℝ) :
    MonotoneOn (waitLoss s m a) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (wait_cont hs m a).continuousOn
  · rw [interior_Ici]
    intro t ht
    exact (wait_deriv hs ht m a).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    have h : 0 < t := ht
    rw [(wait_deriv hs h m a).deriv,waitSlope,avgLoss_closed hs h m,Hpart]
    have hj : 0 < Jpart s m t := div_pos
      (mul_pos (Real.exp_pos _) (Phi_pos _)) (root_pos hs h)
    have hv : variance s t ≤ s := by
      apply sub_nonneg.mp
      rw [variance_split hs h.le]
      positivity
    have ha' : 0 < a := by linarith
    apply mul_nonneg (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right (hv.trans ha) hj.le,
      mul_pos ha' (Phi_pos (dArg s m t))]

theorem one_step_after_cut {s a t : ℝ} (hs : 0 < s) (ha : s ≤ 2*a)
    (ht : 0 ≤ t) (m : ℝ) :
    Real.exp (-((max m 0)^2/(2*s))) ≤ Real.exp (a*t)*avgLoss s m t := by
  have h := wait_after_cut hs ha m (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht) ht
  simpa only [waitLoss,mul_zero,Real.exp_zero,one_mul,avgLoss_zero] using h

theorem Phi_top : Tendsto Phi atTop (𝓝 1) := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have h : Tendsto (fun t : ℝ => ∫ z, (Iic t).indicator phi z) atTop (𝓝 (∫ z, phi z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖phi z‖)
    · exact Eventually.of_forall (fun _ => (hi.indicator measurableSet_Iic).aestronglyMeasurable)
    · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ Iic t
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz,norm_zero]
        exact norm_nonneg _
    · exact hi.norm
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop z] with t ht
      exact (indicator_of_mem (mem_Iic.mpr ht) phi).symm
  have he : (∫ z, phi z) = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  simp only [integral_indicator measurableSet_Iic, he] at h
  exact h

theorem J_right {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    Tendsto (Jpart s m) (𝓝[>] 0) (𝓝 (weight s m)) := by
  have hz : Tendsto (zArg s m) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro k
    let b := max k 1
    have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
    have hu : 0 < m/s/b := by positivity
    have h0 : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [h0.eventually (Iio_mem_nhds hu),self_mem_nhdsWithin] with t h ht
    have ht' : 0 < t := ht
    exact (show k ≤ b from le_max_left _ _).trans
      ((le_div_iff₀ (Real.sqrt_pos.mpr ht')).mpr
        (by linarith [(lt_div_iff₀ hb).mp (show Real.sqrt t < m/s/b from h)]))
  have hr : Tendsto (rootA s) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (rootA s) := by unfold rootA; fun_prop
    simpa [rootA] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hp := Phi_top.comp hz
  unfold Jpart
  simpa only [Function.comp_def,mul_one,div_one] using
    ((tendsto_const_nhds (x := weight s m)).mul hp).div hr one_ne_zero

theorem wait_before_cut {s a m : ℝ} (hs : 0 < s) (ha : 2*a < s) (hm : 0 < m) :
    ∀ T : ℝ, 0 < T → ∃ t : ℝ, 0 < t ∧ t < T ∧ waitLoss s m a t < waitLoss s m a 0 := by
  intro T hT
  have hw : 0 < weight s m := Real.exp_pos _
  have hv : Tendsto (variance s) (𝓝[>] 0) (𝓝 s) := by
    have hc : ContinuousAt (variance s) 0 := by
      unfold variance
      fun_prop (disch := simp)
    simpa [variance] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have hf : Tendsto (avgLoss s m) (𝓝[>] 0) (𝓝 (weight s m)) := by
    have h0 : avgLoss s m 0 = weight s m := by
      rw [avgLoss_zero,max_eq_left hm.le,weight,neg_div]
    rw [← h0]
    exact (avgLoss_continuous hs m).continuousWithinAt.tendsto
  have he : Tendsto (fun x : ℝ => Real.exp (a*x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ => Real.exp (a*x)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hlim : Tendsto (waitSlope s m a) (𝓝[>] 0)
      (𝓝 (1*(a*weight s m-s*weight s m/2))) :=
    he.mul (((tendsto_const_nhds (x := a)).mul hf).sub ((hv.mul (J_right hs hm)).div_const 2))
  have hl : 1*(a*weight s m-s*weight s m/2) < 0 := by linarith [mul_lt_mul_of_pos_right ha hw]
  have hneg : {x | waitSlope s m a x < 0} ∈ 𝓝[>] (0:ℝ) := hlim.eventually (Iio_mem_nhds hl)
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hT hδ)
  have htT := (lt_min_iff.mp ht').1
  have htδ := (lt_min_iff.mp ht').2
  have hanti : StrictAntiOn (waitLoss s m a) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) (wait_cont hs m a).continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(wait_deriv hs hx.1 m a).deriv]
    exact hd ⟨hx.1,hx.2.trans htδ⟩
  exact ⟨t,ht,htT,hanti ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht⟩

end IA
