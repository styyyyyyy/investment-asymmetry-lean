import IA.OneStep

/-! Fee invariance conditional on entry, strict demand, and the active
optimizer's exact distance from the information limit. -/
noncomputable section
open Set Filter Topology
namespace IA

def chosen (s m a b q : ℝ) : Prop :=
  0 ≤ q ∧ (∀ t : ℝ, 0 ≤ t → totalLoss s m a b q ≤ totalLoss s m a b t) ∧
  (∀ t : ℝ, 0 ≤ t → totalLoss s m a b t ≤ totalLoss s m a b q → q ≤ t)

theorem entry_strict {s m a b q : ℝ} (h : chosen s m a b q) (hq : 0 < q) :
    totalLoss s m a b q < totalLoss s m a b 0 :=
  lt_of_not_ge (fun h' => hq.not_ge (h.2.2 0 le_rfl h'))

theorem entry_iff {s m a b q : ℝ} (h : chosen s m a b q) :
    0 < q ↔ ∃ t : ℝ, 0 < t ∧ paidLoss s m a b t < avgLoss s m 0 := by
  constructor
  · intro hq
    refine ⟨q,hq,?_⟩
    simpa only [totalLoss,if_pos rfl,if_neg hq.ne'] using entry_strict h hq
  · rintro ⟨t,ht,he⟩
    by_contra! hq
    have hz := le_antisymm hq h.1
    have hle := h.2.1 t ht.le
    rw [hz,totalLoss,if_pos rfl,totalLoss,if_neg ht.ne'] at hle
    exact he.not_ge hle

theorem paid_order {q t : ℝ} (s m a b : ℝ) (hq : 0 < q) (ht : 0 < t) :
    totalLoss s m a b q ≤ totalLoss s m a b t ↔
      waitLoss s m a q ≤ waitLoss s m a t := by
  simp only [totalLoss,if_neg hq.ne',if_neg ht.ne',paidLoss,Real.exp_add,
    mul_assoc,rank_scale,waitLoss]

theorem fee_invariance {s m a b d q t : ℝ}
    (hq : 0 < q) (ht : 0 < t) (h : chosen s m a b q) (h' : chosen s m a d t) :
    q = t := by
  have he := (paid_order s m a b hq ht).mp (h.2.1 t ht.le)
  have he' := (paid_order s m a d ht hq).mp (h'.2.1 q hq.le)
  exact le_antisymm (h.2.2 t ht.le ((paid_order s m a b ht hq).mpr he'))
    (h'.2.2 q hq.le ((paid_order s m a d hq ht).mpr he))

theorem positive_foc {s m a b q : ℝ} (hs : 0 < s) (hq : 0 < q) (h : chosen s m a b q) :
    variance s q*Jpart s m q = 2*a*Hpart s m q := by
  have hl : IsLocalMin (waitLoss s m a) q := by
    filter_upwards [Ioi_mem_nhds hq] with t ht
    exact (paid_order s m a b hq ht).mp (h.2.1 t (mem_Ioi.mp ht).le)
  have he := hl.hasDerivAt_eq_zero (wait_deriv hs hq m a)
  rw [waitSlope,avgLoss_closed hs hq m] at he
  linarith [(mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne']

theorem avgLoss_pos {s q : ℝ} (m : ℝ) (hs : 0 < s) (hq : 0 < q) :
    0 < avgLoss s m q := by
  rw [avgLoss_closed hs hq m,Hpart]
  exact add_pos (Phi_pos _) (div_pos (mul_pos (Real.exp_pos _) (Phi_pos _)) (root_pos hs hq))

/-- Pairwise comparison uses no assumption about derivative order. -/
theorem strict_active_demand {s m a b c d q t : ℝ} (hs : 0 < s) (ha : a < c)
    (hq : 0 < q) (ht : 0 < t) (h : chosen s m a b q) (h' : chosen s m c d t) :
    t < q := by
  have he := (paid_order s m a b hq ht).mp (h.2.1 t ht.le)
  have he' := (paid_order s m c d ht hq).mp (h'.2.1 q hq.le)
  have hp := avgLoss_pos m hs hq
  by_contra! hn
  rcases hn.eq_or_lt with hz | hlt
  · subst t
    have hj : 0 < Hpart s m q := by rw [← avgLoss_closed hs hq m]; exact hp
    linarith [positive_foc hs hq h,positive_foc hs hq h',mul_lt_mul_of_pos_right ha hj]
  · have hscale (x : ℝ) : waitLoss s m c x =
        Real.exp ((c-a)*x)*waitLoss s m a x := by
      unfold waitLoss
      rw [← mul_assoc,← Real.exp_add,show (c-a)*x+a*x = c*x by ring]
    rw [hscale t,hscale q] at he'
    have hp' : 0 < waitLoss s m a q := mul_pos (Real.exp_pos _) hp
    have hl := mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (sub_pos.mpr ha))) hp'
    exact hl.not_ge ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans he')

theorem active_distance {s m a b q : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hq : 0 < q) (h : chosen s m a b q) :
    q < 1/(2*a)-1/s ∧
    (1/(2*a)-1/s)-q = Phi (dArg s m q)/(2*a*Hpart s m q) := by
  have hh := avgLoss_pos m hs hq
  rw [avgLoss_closed hs hq m] at hh
  have hj : Jpart s m q < Hpart s m q := lt_add_of_pos_left _ (Phi_pos _)
  have he : (1/(2*a)-1/s)-q = 1/(2*a)-1/variance s q := by
    rw [precision hs hq.le]; ring
  have hr := static_gap (variance_pos hs hq.le) (by positivity : 0 < 2*a)
    hh hj (positive_foc hs hq h) he
  exact ⟨hr.1,hr.2.trans (by rw [Hpart]; ring)⟩

theorem fee_exclusion {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (m a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    totalLoss s m a b 0 < totalLoss s m a b t := by
  have hc : Continuous (paidLoss s m a b) :=
    (show Continuous (fun t : ℝ => Real.exp (b+a*t)) by fun_prop).mul
      (avgLoss_continuous hs m)
  have he : avgLoss s m 0 < paidLoss s m a b 0 := by
    simp only [paidLoss,mul_zero,add_zero,avgLoss_zero]
    exact lt_mul_of_one_lt_left (Real.exp_pos _) (Real.one_lt_exp_iff.mpr hb)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), avgLoss s m 0 < paidLoss s m a b t :=
    hc.continuousWithinAt.eventually (Ioi_mem_nhds he)
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  refine ⟨ε,hε,?_⟩
  intro t ht ht'
  rw [totalLoss, if_pos rfl,totalLoss,if_neg ht.ne']
  exact h ⟨ht,ht'⟩

end IA
