import ExtremeStopping.Classes.Transfer

/-! Placing a common exact time near any prescribed real time, even in a given time class. -/

namespace Extreme.Classes

open Real Filter

theorem clock_lattice {a : ℝ} (ha : 0 < a) {h : ℕ} (hh : 0 < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ t y : ℝ, ∀ e : ℕ, ∃ m n : ℤ,
      |(m:ℝ)-t| ≤ L ∧ |(n:ℝ)-y| ≤ L ∧ n ≡ e [ZMOD h] ∧
      y*log 2-t*log 3+a/4 < n*log 2-m*log 3 ∧
      n*log 2-m*log 3 ≤ y*log 2-t*log 3+a/2 := by
  have hh' : 0 < (h:ℝ) := by positivity
  obtain ⟨C,hC,hs⟩ := bounded_pair_shift (show 0 < a/h by positivity)
  refine ⟨h*C,by positivity,?_⟩
  intro t y e
  obtain ⟨m,n,hm,hn,h1,h2⟩ := hs (t/h) ((y-e)/h)
  refine ⟨h*m,e+h*n,?_,?_,(Int.modEq_add_modulus_mul_iff.mpr Int.ModEq.rfl).symm,?_,?_⟩
  · push_cast
    rw [show h*(m:ℝ)-t = h*((m:ℝ)-t/h) by rw [mul_sub,mul_div_cancel₀ _ hh'.ne'],
      abs_mul,abs_of_pos hh']
    exact mul_le_mul_of_nonneg_left hm hh'.le
  · push_cast
    rw [show (e:ℝ)+h*n-y = h*((n:ℝ)-(y-e)/h) by
      rw [mul_sub,mul_div_cancel₀ _ hh'.ne']; ring,abs_mul,abs_of_pos hh']
    exact mul_le_mul_of_nonneg_left hn hh'.le
  · push_cast
    linarith only [mul_lt_mul_of_pos_left h1 hh',
      congrArg (fun x => x*log 2) (mul_div_cancel₀ (y-e) hh'.ne'),
      congrArg (fun x => x*log 3) (mul_div_cancel₀ t hh'.ne'),
      mul_div_cancel₀ a hh'.ne']
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left h2 hh'.le,
      congrArg (fun x => x*log 2) (mul_div_cancel₀ (y-e) hh'.ne'),
      congrArg (fun x => x*log 3) (mul_div_cancel₀ t hh'.ne'),
      mul_div_cancel₀ a hh'.ne']

/-- A whole compact interval of target slopes fits inside the one-sided
supply. Neither the tolerances p,g nor the clock gap L depend on the
modulus imposed on the starts. -/
theorem sector {r R v : ℝ} (hv : 0 < v) (hd : log 3 < v*log 2)
    (hr : 1/log 2 < r) (hR : R < v/(v*log 2-log 3)) :
    ∃ p g : ℝ, 0 < p ∧ 0 < g ∧
      ∀ A : ℝ, 1 < A → ∀ h : ℕ, 0 < h → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, r*log X ≤ y → y ≤ R*log X →
        ∀ e : ℕ, ∃ m n : ℕ,
        Window p g v A X m n ∧ |(n:ℝ)-y| ≤ L ∧ n ≡ e [MOD h] := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  let p := (r*log 2-1)/(2*log 3)
  let g := (v-R*(v*log 2-log 3))/(2*log 3)
  have hp : 0 < p := div_pos (sub_pos.mpr ((div_lt_iff₀ h₂).mp hr)) (by positivity)
  have hg : 0 < g := div_pos (sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hd)).mp hR)) (by positivity)
  have hep : p*(2*log 3) = r*log 2-1 := div_mul_cancel₀ _ (by positivity)
  have heg : g*(2*log 3) = v-R*(v*log 2-log 3) := div_mul_cancel₀ _ (by positivity)
  refine ⟨p,g,hp,hg,?_⟩
  intro A hA h hh
  obtain ⟨L,hL,hl⟩ := clock_lattice (log_pos hA) hh
  refine ⟨L,hL,?_⟩
  filter_upwards [(tendsto_log_atTop.atTop_mul_const hp).eventually (eventually_ge_atTop L),
    (tendsto_log_atTop.atTop_mul_const hg).eventually (eventually_ge_atTop ((1+v)*L))]
    with X hXp hXg
  change L ≤ log X*p at hXp
  change (1+v)*L ≤ log X*g at hXg
  intro y hy hy' e
  let t := (y*log 2-log X)/log 3
  have he : t*log 3 = y*log 2-log X := div_mul_cancel₀ _ h₃.ne'
  have htp : 2*p*log X ≤ t := by
    apply (mul_le_mul_iff_left₀ h₃).mp
    linarith only [he,mul_le_mul_of_nonneg_right hy h₂.le,congrArg (fun x => x*log X) hep]
  have htg : 2*g*log X ≤ y-v*t := by
    apply (mul_le_mul_iff_left₀ h₃).mp
    linarith only [congrArg (fun x => v*x) he,congrArg (fun x => x*log X) heg,
      mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr hd.le)]
  obtain ⟨m,n,hm,hn,heq,h1,h2⟩ := hl t y e
  have hmp : p*log X ≤ m := by linarith only [htp,(abs_le.mp hm).1,hXp]
  have hng : g*log X ≤ (n:ℝ)-v*m := by
    linarith only [htg,hXg,(abs_le.mp hn).1,mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hv.le]
  have hm0 : 0 ≤ (m:ℝ) := by linarith only [hmp,hXp,hL]
  have hn0 : 0 ≤ (n:ℝ) := by
    linarith only [hXg,hng,mul_nonneg hv.le hm0,show 0 < (1+v)*L by positivity]
  have hm' : (m.toNat:ℤ) = m := Int.toNat_of_nonneg (by exact_mod_cast hm0)
  have hn' : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by exact_mod_cast hn0)
  have eqm : (m.toNat:ℝ) = m := by rw [← Int.cast_natCast,hm']
  have eqn : (n.toNat:ℝ) = n := by rw [← Int.cast_natCast,hn']
  refine ⟨m.toNat,n.toNat,?_,by rw [eqn]; exact hn,?_⟩
  · unfold Window
    rw [eqm,eqn]
    exact ⟨hmp,hng,by linarith only [he,h1],by linarith only [he,h2]⟩
  · rw [←Int.natCast_modEq_iff,hn']
    exact heq

end Extreme.Classes
