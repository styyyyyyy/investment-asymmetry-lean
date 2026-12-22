import IA.Model

/-! Deterministic implications of the stopping estimates in OA.5.
All stochastic estimates used as premises are visible in the types. -/
noncomputable section
open Set Filter Topology
namespace IA

def horizon (s a : ℝ) : ℝ := max (1/(2*a) - 1/s) 0

theorem before_horizon {s a q : ℝ} (hs : 0 < s) (ha : 0 < a) (hq : 0 ≤ q) :
    q < horizon s a ↔ 2*a < variance s q := by
  rw [horizon, lt_max_iff, or_iff_left (not_lt.mpr hq), lt_sub_iff_add_lt]
  have hv := variance_pos hs hq
  rw [add_comm, ← precision hs hq]
  rw [div_lt_div_iff₀ hv (by positivity : 0 < 2*a), one_mul, one_mul]

theorem horizon_positive {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 < horizon s a ↔ 2*a < s := by
  simpa [variance] using before_horizon hs ha (le_refl (0 : ℝ))

/-- Algebra after dividing g_q and g_xx by the negative exercise utility. -/
theorem active_generator {s : ℝ} (hs : 0 < s) (y a : ℝ) :
    y^2/2 - a + s^2/2*(1/s - y^2/s^2) = s/2-a := by
  field_simp
  all_goals ring

theorem positive_exit_gain {s a k : ℝ} (h : 2*a < s) (hk : 0 < k)
    (hchoice : 2*a/(s-2*a) < k) : 0 < s*k/(2*(k+1))-a := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity : 0 < 2*(k+1))).mpr
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hchoice]

theorem strict_continuation {V g coeff : ℝ} {r : ℝ → ℝ}
    (hp : 0 < coeff)
    (small : Tendsto (fun e => r e/e^2) (𝓝[>] 0) (𝓝 0))
    (feasible : ∀ᶠ e in 𝓝[>] (0 : ℝ), g + coeff*e^2 + r e ≤ V) :
    g < V := by
  have hb := small.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hp))
  have hE : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨e,he,hr,hv⟩ := (hE.and (hb.and feasible)).exists
  have hpos : 0 < e := he
  have hl : -coeff < r e/e^2 := hr
  linarith [(lt_div_iff₀ (pow_pos hpos 2)).mp hl]

/-- First inequality is the stopped martingale bound after clearing d².
The second is the occupation estimate. The last is the exponential tangent bound. -/
theorem stop_far {s S T d a P M E L : ℝ} (hs : 0 < S) (ht : 0 ≤ T)
    (hd : 0 < d) (he : 0 ≤ E)
    (hit : P*d^2 ≤ s^2*E)
    (moment : M ≤ s^2*T*P)
    (tangent : 1 + a*E - M/(2*S) ≤ L)
    (far : s^4*T ≤ 2*a*S*d^2) : 1 ≤ L := by
  have h1 := mul_le_mul_of_nonneg_left hit (mul_nonneg (sq_nonneg s) ht)
  have h2 := mul_le_mul_of_nonneg_right moment (sq_nonneg d)
  have h3 := mul_le_mul_of_nonneg_right far he
  have h4 : M ≤ a*E*(2*S) := by
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_right hbad (pow_pos hd 2)
    linarith
  linarith [(div_le_iff₀ (by positivity : 0 < 2*S)).mpr h4]

/-- The same ratio estimate applies to the tilted upper bound for a cap. -/
theorem loss_to_stop {g L : ℝ} (hg : g < 0) (h : 1 ≤ L) : g*L ≤ g := by
  simpa using mul_le_mul_of_nonpos_left h hg.le

/-- Extract the unique lower exercise ray from the value function,
including strict separation of the boundary from the investment threshold. -/
theorem lower_region {h g : ℝ → ℝ} {R L : ℝ} (hL : L ≤ R)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (stop : h L = g L)
    (cont : ∀ x, R ≤ x → g x < h x) :
    ∃ b, L ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  let S := Icc L R ∩ {x | h x = g R}
  have hclosed : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hmem : L ∈ S := ⟨⟨le_rfl,hL⟩,stop.trans (flat L hL)⟩
  have hid : ContinuousOn (fun x : ℝ => x) S := continuous_id.continuousOn
  obtain ⟨b,hb,hmx⟩ := hclosed.exists_isMaxOn ⟨L,hmem⟩ hid
  have hbR : b ≤ R := hb.1.2
  have hbe : h b = g R := hb.2
  have hbr : b < R := by
    apply lt_of_le_of_ne hbR
    intro he
    rw [he] at hbe
    exact (cont R le_rfl).ne hbe.symm
  have iff_stop (x : ℝ) : h x = g x ↔ x ≤ b := by
    constructor
    · intro he
      by_cases hxl : x ≤ L
      · exact hxl.trans hb.1.1
      have hxr : x ≤ R := le_of_not_gt (fun hr => (cont x hr.le).ne he.symm)
      have hxS : x ∈ S := ⟨⟨(lt_of_not_ge hxl).le,hxr⟩,he.trans (flat x hxr)⟩
      exact hmx hxS
    · intro hx
      apply le_antisymm _ (major x)
      rw [flat x (hx.trans hbR), ← hbe]
      exact hm hx
  refine ⟨b,hb.1.1,hbr,iff_stop,?_⟩
  intro x hx
  exact lt_of_le_of_ne (major x) (fun he => hx.not_ge ((iff_stop x).mp he.symm))

theorem payoff_order {b u v : ℝ} (hb : b ≤ 0) (hv : u ≤ v) :
    Real.exp v * b ≤ Real.exp u * b :=
  mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hv) hb

theorem cost_order {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (y : ℝ) (hy : y ≤ 0) :
    Real.exp (b*t)*y ≤ Real.exp (a*t)*y :=
  payoff_order hy (mul_le_mul_of_nonneg_right hab ht)

theorem quadratic_extra {t q : ℝ} (hq : 0 ≤ q) (ht : q ≤ t) :
    0 ≤ t^2-q^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (hq.trans ht) hq)]

theorem value_order {ι : Type*} {f g : ι → ℝ} {v w : ℝ}
    (hf : IsLUB (range f) v) (hg : IsLUB (range g) w)
    (h : ∀ i, f i ≤ g i) : v ≤ w := by
  apply hf.2
  rintro _ ⟨i,rfl⟩
  exact (h i).trans (hg.1 ⟨i,rfl⟩)

theorem stop_inclusion {ι : Type*} {f g : ι → ℝ} {v w z : ℝ}
    (hf : IsLUB (range f) v) (hg : IsLUB (range g) w)
    (h : ∀ i, f i ≤ g i) (now : z ≤ v) (old : w = z) : v = z :=
  le_antisymm ((value_order hf hg h).trans_eq old) now

theorem earlier_stop {S T : Set ℝ} {x y : ℝ} (h : S ⊆ T)
    (hx : IsLeast S x) (hy : IsLeast T y) : y ≤ x := hy.2 (h hx.1)

end IA
