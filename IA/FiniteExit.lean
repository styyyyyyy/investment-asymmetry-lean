import IA.Asymmetry

/-! Finite-cap estimates in Sections 2 and 3 of the proof note.
The moment conditions use elapsed time. All bounds concern one starting state. -/
noncomputable section
open Set MeasureTheory
namespace IA

/-- C is 1 at the time cap and 0 on an earlier exit. -/
theorem exit_point {k e y C : ℝ} (hk : 0 < k) (he : 0 < e)
    (hlo : -e ≤ y) (hhi : y ≤ k*e)
    (hc : C = 1 ∨ (C = 0 ∧ (y = -e ∨ y = k*e))) :
    k/(1+k)*(y^2 + e*y) - (k*e)^2*C ≤ (max y 0)^2 := by
  have hd : 0 < 1+k := by positivity
  have ha : 0 ≤ k/(1+k) := (div_pos hk hd).le
  rcases hc with h | ⟨h,h'⟩
  · rw [h,mul_one]
    rcases le_total y 0 with hy | hy
    · have hl : y^2+e*y ≤ 0 := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hy (show 0 ≤ y+e by linarith)]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hl, sq_nonneg (k*e), sq_nonneg (max y 0)]
    · have hl : y^2+e*y ≤ (k*e)^2+e*(k*e) := by
        linarith [mul_le_mul_of_nonneg_right hhi hy,
          mul_le_mul_of_nonneg_left hhi (mul_pos hk he).le,
          mul_le_mul_of_nonneg_left hhi he.le]
      have eq : k/(1+k)*((k*e)^2+e*(k*e)) = (k*e)^2 := by
        field_simp
        all_goals ring
      linarith [mul_le_mul_of_nonneg_left hl ha, sq_nonneg (max y 0)]
  · rw [h,mul_zero,sub_zero]
    rcases h' with h' | h'
    · rw [h',max_eq_right (neg_nonpos.mpr he.le)]
      exact le_of_eq (by ring)
    · rw [h',max_eq_left (mul_pos hk he).le]
      apply le_of_eq
      field_simp
      all_goals ring

/-- A lower bound on the fraction of eliminated loss. -/
theorem exp_relief {z : ℝ} (hz : 0 ≤ z) :
    z/(1+z) ≤ 1-Real.exp (-z) := by
  have h : 0 < 1+z := by positivity
  have he : 1+z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le h he
  rw [one_div,one_div] at hi
  have hid : z/(1+z) = 1-(1+z)⁻¹ := by
    field_simp
    all_goals ring
  rw [hid]
  exact sub_le_sub_left hi 1

theorem relief_bound {m s u b : ℝ} (hm : 0 ≤ m) (hu : 0 < u)
    (hs : u ≤ s) (hb : m ≤ b) :
    m/(2*s+b) ≤ 1-Real.exp (-(m/(2*u))) := by
  have hp : 0 < 2*u+m := by positivity
  have hratio : m/(2*u+m) = (m/(2*u))/(1+m/(2*u)) := by
    have hx : 0 < 1+m/(2*u) := by positivity
    field_simp
  calc
    _ ≤ m/(2*u+m) := div_le_div_of_nonneg_left hm hp (by linarith)
    _ = _ := hratio
    _ ≤ _ := exp_relief (by positivity)

/-- No Taylor remainder or exit-time tail is needed. -/
theorem finite_gain {s a k e η u D P M Z L : ℝ}
    (hs : 0 < s) (hk : 0 < k) (hη : 0 < η) (hD : 0 < D)
    (cap : η*P ≤ D) (varianceBound : u^2*D ≤ Z)
    (moment : k/(1+k)*Z - (k*e)^2*P ≤ M)
    (loss : M/(2*s+(k*e)^2) - a*Real.exp (a*η)*D ≤ 1-L)
    (choice : a*Real.exp (a*η)*(2*s+(k*e)^2) + (k*e)^2/η < k/(1+k)*u^2) :
    L < 1 := by
  have hc := mul_lt_mul_of_pos_right choice hD
  have hv := mul_le_mul_of_nonneg_left varianceBound
    (show 0 ≤ k/(1+k) by positivity)
  have hp := mul_le_mul_of_nonneg_left cap (show 0 ≤ (k*e)^2/η by positivity)
  have he : (k*e)^2/η*(η*P) = (k*e)^2*P := by field_simp
  rw [he] at hp
  have hm : a*Real.exp (a*η)*D < M/(2*s+(k*e)^2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*s+(k*e)^2)).mpr
    linarith
  linarith

/-- Integrate the capped exit inequality, eliminating the linear term
with the sampled martingale mean. -/
theorem exit_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {y C : Ω → ℝ} {k e : ℝ} (hk : 0 < k) (he : 0 < e)
    (iy : Integrable y μ) (ic : Integrable C μ)
    (iz : Integrable (fun ω => (y ω)^2) μ)
    (im : Integrable (fun ω => (max (y ω) 0)^2) μ)
    (mean : (∫ ω, y ω ∂μ) = 0)
    (path : ∀ᵐ ω ∂μ, -e ≤ y ω ∧ y ω ≤ k*e ∧
      (C ω = 1 ∨ (C ω = 0 ∧ (y ω = -e ∨ y ω = k*e)))) :
    k/(1+k)*(∫ ω, (y ω)^2 ∂μ) - (k*e)^2*(∫ ω, C ω ∂μ) ≤
      ∫ ω, (max (y ω) 0)^2 ∂μ := by
  have hl : Integrable (fun ω => k/(1+k)*((y ω)^2 + e*y ω)) μ :=
    (iz.add (iy.const_mul e)).const_mul (k/(1+k))
  have hr := ic.const_mul ((k*e)^2)
  have h :
      (∫ ω, k/(1+k)*((y ω)^2+e*y ω) - (k*e)^2*C ω ∂μ) ≤
      ∫ ω, (max (y ω) 0)^2 ∂μ := by
    apply integral_mono_ae (hl.sub hr) im
    filter_upwards [path] with ω hω
    exact exit_point hk he hω.1 hω.2.1 hω.2.2
  rw [integral_sub hl hr,integral_const_mul,integral_const_mul,
    integral_add iz (iy.const_mul e),integral_const_mul,mean,mul_zero,add_zero] at h
  exact h

/-- If the rule reaches the boundary before its cap, increments after
that first contact account for the entire terminal positive part. -/
theorem hit_point {z y d : ℝ}
    (hit : z = d ∨ (y = z ∧ y ≤ d)) :
    (max (y-d) 0)^2 ≤ (y-z)^2 := by
  rcases hit with h | ⟨h,h'⟩
  · rw [h]
    rcases le_total (y-d) 0 with h1 | h1
    · rw [max_eq_right h1,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left h1]
  · rw [max_eq_right (sub_nonpos.mpr h'), h, sub_self]

theorem sampled_variance {Y Z C U V : ℝ} (cross : C = Z)
    (late : Y = V) (early : Z = U) :
    Y-2*C+Z = V-U := by linarith

/-- The rule index ranges over all admissible bounded continuations.
Only rule-level estimates are assumed. No maximizing rule is needed. -/
theorem stop_from_rules {ι : Type*} {f : ι → ℝ} {value g s S T d a : ℝ}
    (hS : 0 < S) (hT : 0 ≤ T) (hd : 0 < d) (hg : g < 0)
    (hfar : s^4*T ≤ 2*a*S*d^2)
    (lub : IsLUB (range f) value) (now : g ≤ value)
    (rules : ∀ i, ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1 + a*E - M/(2*S) ≤ L ∧ f i = g*L) : value = g := by
  apply terminal_stop f value g lub now
  intro i
  obtain ⟨P,M,E,L,he,hp,hm,ht,eq⟩ := rules i
  rw [eq]
  exact loss_to_stop hg (stop_far hS hT hd he hp hm ht hfar)

end IA
