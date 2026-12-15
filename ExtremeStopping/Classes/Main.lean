import ExtremeStopping.Classes.Clocks

/-! Syndetically many shared first-hit clocks, with optional congruence on the time. -/

namespace Extreme.Classes

open Real Filter

theorem band (menu : UniformMenuTheorem) {u r R : ℝ}
    (hu : 1 < u) (he : G u = log 3) (hr : 1/log 2 < r) (hR : R < u/(u*log 2-log 3)) :
    ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ h : ℕ, 0 < h → ∃ L : ℝ, 0 < L ∧
      ∀ q : ℕ, 0 < q → ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, r*log X ≤ y → y ≤ R*log X →
      ∀ e : ℕ, ∃ n : ℕ, |(n:ℝ)-y| ≤ L ∧ n ≡ e [MOD h] ∧ ∀ c : ℕ, Hits α A X q c n := by
  obtain ⟨v,hv,_,hG,hvd,hRv⟩ := above_critical hu he hR (lt_add_one u)
  have hv' := zero_lt_one.trans (hu.trans hv)
  obtain ⟨δ,hδ,hp⟩ := getPool menu (hu.trans hv) hG hvd
  obtain ⟨p,g,hp',hg,hs⟩ := sector hv' hvd hr hRv
  refine ⟨δ*p/2,by positivity,?_⟩
  intro A hA h hh
  obtain ⟨L,hL,hwin⟩ := hs A hA h hh
  refine ⟨L,hL,?_⟩
  intro q hq
  filter_upwards [hwin,transfer hv' hδ hp' hg hA hp hq] with X hw ht
  intro y hy hy' e
  obtain ⟨m,n,h0,h1,h2⟩ := hw y hy hy' e
  exact ⟨n,h1,h2,ht m n h0⟩

theorem slow (menu : UniformMenuTheorem) {u c : ℝ}
    (hu : 1 < u) (he : G u = log 3) (hc : c < u/(u*log 2-log 3)) :
    ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h →
      ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, ∃ n : ℕ, n ≡ e [MOD h] ∧ ∀ r : ℕ,
      ∃ t : Finset ℕ, X^α ≤ (t.card:ℝ) ∧ ∀ b ∈ t,
        X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ r [MOD q] ∧ First b 1 n ∧ c*log b < n := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have h1 : 1/log 2 < u/(u*log 2-log 3) :=
    (div_lt_div_iff₀ h₂ (sub_pos.mpr (critical_drift hu he))).mpr (by linarith only [h₃])
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hc h1)
  obtain ⟨hcv,hvv⟩ := max_lt_iff.mp hv
  have hgap : 0 < v-max c 0 := sub_pos.mpr (max_lt hcv ((by positivity : 0 < 1/log 2).trans hvv))
  obtain ⟨α,hα,hs⟩ := band menu hu he hvv hv'
  refine ⟨α,hα,?_⟩
  intro A hA q h hq hh
  obtain ⟨L,_,hl⟩ := hs A hA h hh
  filter_upwards [hl q hq,eventually_ge_atTop (1:ℝ),
    (tendsto_log_atTop.atTop_mul_const hgap).eventually
      (eventually_gt_atTop (L+max c 0*log A))] with X hX hx hlarge
  change L+max c 0*log A < log X*(v-max c 0) at hlarge
  intro e
  obtain ⟨n,hn,heq,hr⟩ := hX (v*log X) le_rfl le_rfl e
  refine ⟨n,heq,?_⟩
  intro r
  obtain ⟨s,hsize,ht⟩ := hr r
  refine ⟨s,hsize,?_⟩
  intro b hb
  obtain ⟨hlo,hhi,heq',hf⟩ := ht b hb
  refine ⟨hlo,hhi,heq',hf,?_⟩
  have hb' := hx.trans hlo
  have hu' := log_le_log (zero_lt_one.trans_le hb') hhi.le
  rw [log_mul (by linarith only [hA]) (by linarith only [hx])] at hu'
  calc
    _ ≤ max c 0*log b := mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg hb')
    _ ≤ max c 0*(log A+log X) := mul_le_mul_of_nonneg_left hu' (le_max_right _ _)
    _ < _ := by linarith only [hlarge,(abs_le.mp hn).1]

end Extreme.Classes
