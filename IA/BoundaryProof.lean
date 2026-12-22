import IA.FiniteExit

/-! A direct finite-exit route to Proposition 4. Choose e = η in the note.
Stochastic premises are per rule and per feasible exit strategy. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem log_after_horizon {a s t : ℝ} (hs : 0 < s) (ha : s ≤ 2*a) (ht : 0 ≤ t) :
    1 ≤ Real.exp (a*t-Real.log (1+s*t)/2) := by
  apply Real.one_le_exp_iff.mpr
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s*t)
  linarith [mul_le_mul_of_nonneg_right ha ht]

theorem one_step_stop {a s t L r : ℝ} (hs : 0 < s) (ha : s ≤ 2*a)
    (ht : 0 ≤ t) (hr : r < 0)
    (normal : Real.exp (a*t-Real.log (1+s*t)/2) ≤ L) : r*L ≤ r :=
  loss_to_stop hr ((log_after_horizon hs ha ht).trans normal)

theorem choose_exit {s a T : ℝ} (hs : 2*a < s) (ha : 0 < a) (hT : 0 < T) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ η < T ∧
    a*Real.exp (a*η)*(2*s+(k*η)^2)+(k*η)^2/η < k/(1+k)*(variance s η)^2 := by
  let k := 2*a/(s-2*a)+1
  have h0 : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
  have h1 : 0 < s-2*a := sub_pos.mpr hs
  have hk : 0 < k := by unfold k; positivity
  have hk' : 2*a/(s-2*a) < k := by unfold k; linarith
  have hbase : 2*a*s < k/(1+k)*s^2 := by
    have h2 := (div_lt_iff₀ h1).mp hk'
    have h3 : 2*a*(1+k) < k*s := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 1+k)]
    linarith [mul_lt_mul_of_pos_right h3 h0]
  let margin := fun t : ℝ => k/(1+k)*(variance s t)^2 -
    (a*Real.exp (a*t)*(2*s+(k*t)^2)+k^2*t)
  have hm : 0 < margin 0 := by
    simp only [margin,variance,mul_zero,add_zero,div_one,Real.exp_zero,mul_one]
    linarith
  have hc : ContinuousAt margin 0 := by
    unfold margin variance
    fun_prop (disch := simp)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < margin t :=
    hc.continuousWithinAt.eventually (Ioi_mem_nhds hm)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  obtain ⟨t,ht,ht',hmt⟩ := (hp.and (hb.and he)).exists
  refine ⟨k,t,hk,ht,ht',?_⟩
  have heq : (k*t)^2/t = k^2*t := by
    field_simp
  rw [heq]
  exact sub_pos.mp hmt

/-- D is expected elapsed time, P is the probability of the time cap, M and Z
are the positive-part and total second moments, and L is relative loss. -/
theorem boundary_from_rules {ι : Type*} {h g : ℝ → ℝ} {f : ι → ℝ}
    {R s a S T d : ℝ} (hs : 2*a < s) (ha : 0 < a) (hS : 0 < S)
    (ht : 0 < T) (hd : 0 < d) (far : s^4*T ≤ 2*a*S*d^2)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (hg : g R < 0)
    (interior : ∀ x, R < x → g x < h x)
    (lub : IsLUB (range f) (h (R-d)))
    (rules : ∀ i, ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1+a*E-M/(2*S) ≤ L ∧ f i = g (R-d)*L)
    (exits : ∀ k η : ℝ, 0 < k → 0 < η → η < T →
      ∃ D P M Z L : ℝ, 0 < D ∧ η*P ≤ D ∧ (variance s η)^2*D ≤ Z ∧
      k/(1+k)*Z - (k*η)^2*P ≤ M ∧
      M/(2*s+(k*η)^2)-a*Real.exp (a*η)*D ≤ 1-L ∧ g R*L ≤ h R) :
    ∃ b, R-d ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  have hL : R-d ≤ R := sub_le_self _ hd.le
  have hn : g (R-d) < 0 := by rw [flat _ hL]; exact hg
  have he := stop_from_rules hS ht.le hd hn far lub (major _) rules
  apply lower_region hL hc hm major flat he
  intro x hx
  rcases hx.eq_or_lt with hxr | hxr
  · subst x
    obtain ⟨k,η,hk,hη,hT,choice⟩ := choose_exit hs ha ht
    obtain ⟨D,P,M,Z,L,hD,cap,hv,hp,hl,feas⟩ := exits k η hk hη hT
    have hs0 : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
    have hlt := finite_gain hs0 hk hη hD cap hv hp hl choice
    have hgain := mul_lt_mul_of_neg_left hlt hg
    rw [mul_one] at hgain
    exact hgain.trans_le feas
  · exact interior x hxr

end IA
