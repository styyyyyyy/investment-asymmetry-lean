import IA.Stopping

/-! Conditional assembly of Proposition 4 at a fixed pre-horizon state.
The two probabilistic inputs are the stopped-moment estimates and the
asymmetric exit expansion. Neither is postulated as a global constant. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem lower_boundary {h g : ℝ → ℝ} {R s a S T d A : ℝ}
    (hs : 2*a < s) (ha : 0 < a) (hS : 0 < S) (ht : 0 ≤ T)
    (hd : 0 < d) (hA : 0 < A) (far : s^4*T ≤ 2*a*S*d^2)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (hg : g R = -A)
    (interior : ∀ x, R < x → g x < h x)
    (estimates : ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1 + a*E - M/(2*S) ≤ L ∧ h (R-d) ≤ g (R-d)*L)
    (exit : ∀ k : ℝ, 0 < k → ∃ r : ℝ → ℝ,
      Tendsto (fun e => r e/e^2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        g R + (A*k/s^2 * (s*k/(2*(k+1))-a))*e^2 + r e ≤ h R) :
    ∃ b, R-d ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  have hL : R-d ≤ R := sub_le_self _ hd.le
  obtain ⟨P,M,E,L,he,hp,hM,htan,hvalue⟩ := estimates
  have hr := stop_far hS ht hd he hp hM htan far
  have hneg : g (R-d) < 0 := by
    rw [flat _ hL,hg]
    exact neg_lt_zero.mpr hA
  have hstop := le_antisymm (hvalue.trans (loss_to_stop hneg hr)) (major (R-d))
  apply lower_region hL hc hm major flat hstop
  intro x hx
  rcases hx.eq_or_lt with e | e
  · subst x
    let k := 2*a/(s-2*a)+1
    have h₀ : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
    have h₁ : 0 < s-2*a := sub_pos.mpr hs
    have hk : 0 < k := by unfold k; positivity
    have hk' : 2*a/(s-2*a) < k := by unfold k; linarith
    obtain ⟨r,hr',hf⟩ := exit k hk
    have co := mul_pos (div_pos (mul_pos hA hk) (pow_pos h₀ 2))
      (positive_exit_gain hs hk hk')
    exact strict_continuation co hr' hf
  · exact interior x e

theorem terminal_stop {ι : Type*} (f : ι → ℝ) (V g : ℝ)
    (value : IsLUB (range f) V) (now : g ≤ V)
    (supermartingale : ∀ i, f i ≤ g) : V = g := by
  apply le_antisymm _ now
  apply value.2
  rintro _ ⟨i,rfl⟩
  exact supermartingale i

end IA
