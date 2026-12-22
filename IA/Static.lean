import IA.Model

/-! Static choice. H and J denote the two factors in OA.5.
Analytic inputs are explicit in each theorem. -/
noncomputable section
open Set Filter Topology
namespace IA

def gain (K D H₀ H : ℝ) : ℝ := Real.exp (-K) * (H₀ - Real.exp D * H)

theorem gain_formula (K D H₀ H : ℝ) :
    -Real.exp (D-K)*H - (-Real.exp (-K)*H₀) = gain K D H₀ H := by
  rw [sub_eq_add_neg D K, Real.exp_add]
  unfold gain
  ring

theorem gain_positive (K D H₀ H : ℝ) :
    0 < gain K D H₀ H ↔ Real.exp D * H < H₀ := by
  unfold gain
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).trans sub_pos

theorem fixed_jump {D H : ℝ} (K : ℝ) (hD : 0 < D) (hH : 0 < H) :
    gain K D H H < 0 := by
  have h := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hD) hH
  rw [Real.exp_zero, one_mul] at h
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr h)

theorem no_jump (K H : ℝ) : gain K 0 H H = 0 := by
  simp [gain]

theorem rank_scale (a x y : ℝ) :
    Real.exp a * x ≤ Real.exp a * y ↔ x ≤ y := by
    constructor
    · intro h
      by_contra! hn
      exact (mul_lt_mul_of_pos_left hn (Real.exp_pos a)).not_ge h
    · exact fun h => mul_le_mul_of_nonneg_left h (Real.exp_pos a).le

theorem full_info {D P H : ℝ} (K : ℝ) (hP : 0 < P) (hH : 0 < H) :
    0 < gain K D H P ↔ D < Real.log H - Real.log P := by
  rw [gain_positive, ← Real.log_lt_log_iff (mul_pos (Real.exp_pos D) hP) hH,
    Real.log_mul (Real.exp_pos D).ne' hP.ne', Real.log_exp, lt_sub_iff_add_lt]

theorem risk_derivative (R κ C γ H₀ H : ℝ) :
    HasDerivAt (fun u => gain (u*R*κ) (u*R*C) H₀ H)
      (-R*κ*gain (γ*R*κ) (γ*R*C) H₀ H + R*C*(-Real.exp (γ*R*C-γ*R*κ)*H)) γ := by
  have hK := (((hasDerivAt_id γ).mul_const R).mul_const κ).neg.exp
  have hC := ((((hasDerivAt_id γ).mul_const R).mul_const C).exp.mul_const H).const_sub H₀
  unfold gain
  convert hK.mul hC using 1
  simp only [Pi.neg_apply, id_eq]
  rw [sub_eq_add_neg (γ*R*C) (γ*R*κ), Real.exp_add]
  ring

theorem risk_sign {R κ cost v u : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hc : 0 < cost) (hv : 0 < v) (hu : u < 0) :
    -R*κ*v + R*cost*u < 0 := by
  have h := mul_nonneg (mul_nonneg hR.le hκ) hv.le
  linarith [mul_neg_of_pos_of_neg (mul_pos hR hc) hu]

theorem marginal {q s J H L D K : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f (-s*J/2) q) (he : f q = H) :
    HasDerivAt (fun x => -Real.exp (D + L*(x-q))*f x + K)
      (Real.exp D * (s*J/2 - L*H)) q := by
  have hd : HasDerivAt (fun x : ℝ => D + L*(x-q)) L q := by
    simpa using (((hasDerivAt_id q).sub_const q).const_mul L).const_add D
  convert ((hd.exp.neg.mul hf).add_const K) using 1
  simp only [Pi.neg_apply, he, sub_self, mul_zero, add_zero]
  ring

theorem marginal_at_equal (s L : ℝ) :
    s*(1/2) / 2 - L*1 = (s-4*L)/4 := by ring

theorem zero_cost_strict {s J : ℝ} (D H : ℝ) (hs : 0 < s) (hj : 0 < J) :
    0 < Real.exp D * (s*J/2 - 0*H) := by
  rw [zero_mul, sub_zero]
  positivity

theorem curvature {s H J L L' H'' : ℝ}
    (hs : 0 < s) (hj : 0 < J) (hjh : J ≤ H) (hl : 0 ≤ L')
    (h2 : 3*s^2*J/4 ≤ H'') :
    0 < H'' + 2*L*(-s*J/2) + (L^2 + L')*H := by
  have hp : 0 < J*((L-s/2)^2+s^2/2) := by positivity
  have h1 := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hjh)
  have h3 := mul_nonneg hl (hj.le.trans hjh)
  linarith

theorem j_to_curvature {s J J' : ℝ} (hs : 0 < s) (h : J' ≤ -s*J/2) :
    3*s^2*J/4 ≤ s^2*J/2-s*J'/2 := by
  linarith [mul_le_mul_of_nonneg_left h hs.le]

theorem gross_ce_bound {E H H₀ b : ℝ} (hE : 0 < E) (h₀ : 0 < H₀)
    (lower : b*H₀ ≤ H) (active : E*H < H₀) : E*b < 1 := by
  by_contra! hn
  linarith [mul_le_mul_of_nonneg_left lower hE.le, mul_le_mul_of_nonneg_right hn h₀.le]

theorem static_exists (v : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : UpperSemicontinuousOn v (Icc 0 B))
    (ht : ∀ x, B < x → v x ≤ v 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ B ∧ ∀ x, 0 ≤ x → v x ≤ v q := by
  obtain ⟨q,hq,h⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (nonempty_Icc.mpr hB) isCompact_Icc hu
  refine ⟨q,hq.1,hq.2,?_⟩
  intro x hx
  rcases le_or_gt x B with hb | hb
  · exact h ⟨hx,hb⟩
  · exact (ht x hb).trans (h ⟨le_rfl,hB⟩)

theorem lumpy {v : ℝ → ℝ} {q ε : ℝ} (hq : 0 < q)
    (hsmall : ∀ x, 0 < x → x < ε → v x < v 0)
    (opt : v 0 ≤ v q) : ε ≤ q := by
  exact le_of_not_gt (fun h => (hsmall q hq h).not_ge opt)

theorem choke {G : ℝ → ℝ} {F c : ℝ}
    (bounded : BddAbove ((fun q => (G q - F)/q) '' Ioi 0)) :
    c < sSup ((fun q => (G q - F)/q) '' Ioi 0) ↔
      ∃ q : ℝ, 0 < q ∧ F+c*q < G q := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply csSup_le
    · have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by norm_num)
      exact ⟨_, (1 : ℝ), h1, rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact (div_le_iff₀ hq).mpr (by linarith [hn q hq])
  · rintro ⟨q,hq,h⟩
    have h' : c < (G q-F)/q := (lt_div_iff₀ hq).mpr (by linarith)
    exact h'.trans_le (le_csSup bounded ⟨q,hq,rfl⟩)

/-- Pairwise revealed preference. K(q) can be q or q². -/
theorem demand {f K : ℝ → ℝ} {a b x y : ℝ} (hab : a < b)
    (hK : StrictMonoOn K (Ici 0)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (low : f y - a*K y ≤ f x - a*K x)
    (high : f x - b*K x ≤ f y - b*K y) : y ≤ x := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hK hx hy h))
  linarith

theorem strict_demand {d : ℝ → ℝ} {x y : ℝ}
    (hd : StrictAntiOn d (Ioi 0)) (hx : 0 < x) (hy : 0 < y)
    (h : d x < 0) (e : d y = 0) : y < x := by
  by_contra! hn
  have h1 := hd.antitoneOn hx hy hn
  linarith

theorem static_gap {s S H J q Q : ℝ} (hs : 0 < s) (hS : 0 < S)
    (hh : 0 < H) (hj : J < H) (foc : s*J = S*H)
    (clock : Q-q = 1/S-1/s) :
    q < Q ∧ Q-q = (H-J)/(S*H) := by
  have he : Q-q = (H-J)/(S*H) := by
    rw [clock]
    field_simp
    all_goals linarith
  refine ⟨sub_pos.mp ?_, he⟩
  rw [he]
  exact div_pos (sub_pos.mpr hj) (mul_pos hS hh)

end IA
