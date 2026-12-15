import ExtremeStopping.Intervals.Slow
import ExtremeStopping.Intervals.Growth

/-!
# Uniform input for the interval argument

A fixed branching block strictly below the desired clock and above
the drift threshold suffices. All rounding losses are absorbed by a
linear initial gap and the exact terminal pads.
-/

namespace Extreme
open Real Filter

theorem eventually_linear_exp {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, K*(m : ℝ) < exp (c*m) := by
  have hp : 0 < c/2 := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (log K - log (c/2)))] with m hm hh
  change log K - log (c/2) ≤ m * (c/2) at hh
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl := log_le_sub_one_of_pos (mul_pos hp hm')
  rw [log_mul hp.ne' hm'.ne'] at hl
  apply (log_lt_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul hK.ne' hm'.ne',log_exp]
  linarith only [hh,hl]

private theorem buffer_le {p m B r : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) (hr : r < B) :
    1+3*(p*3^B+3^(r+2)) ≤ (1+3*(3^B+3^(B+2)))*m := by
  have h1 := Nat.mul_le_mul_right (3^B) hp
  have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show r+2 ≤ B+2 by omega)
  have h3 := Nat.mul_le_mul_left (3^(B+2)) hm
  nlinarith only [h1,h2,h3,hm]

private theorem eventually_buffer {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ p r : ℕ, p ≤ m → r < B →
      1+3*(p*3^B+3^(r+2)) < 2^⌊ε*m⌋₊ ∧
      (1+3*((p:ℝ)*3^B+3^(r+2))) ≤ η*2^⌊ε*m⌋₊ := by
  let C : ℕ := 1+3*(3^B+3^(B+2))
  let D := min η 1
  have hD : 0 < D := lt_min hη zero_lt_one
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hl' := eventually_linear_exp (mul_pos hε hl)
    (by dsimp [C]; positivity : 0 < (C:ℝ)*2 / D)
  filter_upwards [hl', eventually_ge_atTop 1] with m h0 hm
  intro p r hp hr
  let s := ⌊ε*m⌋₊
  have ht : ((C:ℝ)*2 / D)*m < (2:ℝ)^(s+1) := by
    refine h0.trans_le ?_
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul, exp_le_exp, log_exp]
    rw [Nat.cast_add, Nat.cast_one]
    have he : ε*m < (s:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [mul_le_mul_of_nonneg_right he.le hl.le]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD,pow_succ] at ht
  have hbuf : 1+3*((p:ℝ)*3^B+3^(r+2)) ≤ (C:ℝ)*m := by
    exact_mod_cast buffer_le hm hp hr
  have hfin : 1+3*((p:ℝ)*3^B+3^(r+2)) < D*2^s := by linarith only [ht,hbuf]
  constructor
  · have h := hfin.trans_le
      (mul_le_mul_of_nonneg_right (min_le_right η 1) (by positivity : (0:ℝ) ≤ 2^s))
    rw [one_mul] at h
    exact_mod_cast h
  · exact hfin.le.trans (mul_le_mul_of_nonneg_right (min_le_left η 1) (by positivity))

/-- A single branching clock gives a one-sided range of slopes. -/
theorem Branch.supply_lower {B H : ℕ} {v : ℝ} (h : Branch B H) (hB : 0 < B)
    (hd : 3^B ≤ 2^H) (hv : (H:ℝ) < v * B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
        -(ε*m) ≤ (n : ℝ) - v*m →
        ∃ s : Finset ℕ, exp (δ*m) ≤ (s.card : ℝ) ∧
          ∀ b ∈ s, 0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ First b 1 n ∧
            (1 - η)*(2 : ℝ)^n ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n := by
  let ε := (v-(H:ℝ)/B)/4
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hε : 0 < ε := div_pos (sub_pos.mpr ((div_lt_iff₀ hB').mpr hv)) (by norm_num)
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨ε,hε,log 2 / (2*B),by positivity,?_⟩
  intro η hη
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε
  filter_upwards [eventually_buffer hε hη B, eventually_ge_atTop (2*B+6),
    ht.eventually (eventually_ge_atTop (6*(B:ℝ)+19))] with m hbuf hm hl
  intro n hn
  let p := (m-3)/B
  let r := (m-3)%B
  let s := ⌊ε*m⌋₊
  have hrem : r < B := Nat.mod_lt _ hB
  have de : m = p*B+(r+3) := by
    have t := Nat.mod_add_div (m-3) B
    rw [mul_comm] at t
    unfold p r
    omega
  have hp₀ : p * B ≤ m := by omega
  have hp : p ≤ m := (Nat.le_mul_of_pos_right _ hB).trans hp₀
  have hp₂ : m ≤ 2*(p*B) := by omega
  change 6*(B:ℝ)+19 ≤ m*ε at hl
  have hs : 4 ≤ s := Nat.le_floor (by push_cast; nlinarith only [hl, Nat.cast_nonneg (α:=ℝ) B])
  have htime : p*H+s+6+(6*r+13) ≤ n := by
    have he : 4*ε = v - (H:ℝ)/B := by dsimp [ε]; ring
    have hf : (s:ℝ) ≤ ε*m := Nat.floor_le (by positivity)
    have hp' : (p:ℝ) * H ≤ (H:ℝ)/B*(m:ℝ) := by
      have hm' : (p:ℝ) * B ≤ m := by exact_mod_cast hp₀
      rw [div_mul_eq_mul_div, le_div_iff₀ hB']
      linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) H)]
    have hrem' : (r : ℝ) ≤ B := by exact_mod_cast hrem.le
    have ha : (p:ℝ)*H+s+6+(6*r+13) ≤ n := by
      linarith only [hl, hf, hp', hrem', hn, congrArg (fun t => t*(m:ℝ)) he,
         mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) m)]
    exact_mod_cast ha
  obtain ⟨hb,hηb⟩ := hbuf p r hp hrem
  obtain ⟨F,hF,ha⟩ := h.integer_supply hd p r s n hs htime hb
  refine ⟨F,?_,?_⟩
  · rw [hF, Nat.cast_pow,Nat.cast_ofNat]
    apply (log_le_log_iff (exp_pos _) (by positivity)).mp
    rw [log_exp, log_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hp' : (m:ℝ) ≤ 2*((p:ℝ)*B) := by exact_mod_cast hp₂
    linarith only [mul_le_mul_of_nonneg_right hp' hlog.le]
  · intro b hx
    obtain ⟨hu,hf,hhi,hlo⟩ := ha b hx
    rw [← de] at hhi hlo
    refine ⟨hu.pos,hu.odd,hu.unit,hf,?_,?_⟩
    · have hreal : (2:ℝ)^s*2^n ≤ 2^s*(3^m*(b:ℝ)) + 2^n*(1+3*((p:ℝ)*3^B+3^(r+2))) := by
        exact_mod_cast hlo
      apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^s)).mp
      change 1 + 3*((p:ℝ)*3^B+3^(r+2)) ≤ η * 2^s at hηb
      linarith only [hreal, mul_le_mul_of_nonneg_left hηb (by positivity : (0:ℝ)≤2^n)]
    · rw [mul_comm]; exact_mod_cast hhi

/-- The original two-sided formulation follows by restriction. -/
theorem Branch.supply {B H : ℕ} {v : ℝ} (h : Branch B H) (hB : 0 < B)
    (hd : 3^B ≤ 2^H) (hv : (H:ℝ) < v * B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
        |(n : ℝ) - v*m| ≤ ε*m →
        ∃ s : Finset ℕ, exp (δ*m) ≤ (s.card : ℝ) ∧
          ∀ b ∈ s, 0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ First b 1 n ∧
            (1 - η)*(2 : ℝ)^n ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n := by
  obtain ⟨ε,hε,δ,hδ,hs⟩ := h.supply_lower hB hd hv
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro η hη
  filter_upwards [hs η hη] with m hm
  exact fun n hn => hm n (abs_le.mp hn).1

/-- An exponential reserve at arbitrarily large lengths, with a fixed upper speed. -/
def Reserve (v : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ᶠ l : ℕ in atTop,
    ∀ x : ℕ, ∃ F : Finset Word, exp (r*l) ≤ (F.card:ℝ) ∧
      ∀ w ∈ F, w.length = l ∧ (clk w:ℝ) ≤ v*l ∧ Legal w x

theorem Reserve.branch {v w : ℝ} (h : Reserve w) (hw : 0 < w)
    (hvw : w < v) (hvd : log 3 < v * log 2) :
    ∃ B H : ℕ, Branch B H ∧ 0 < B ∧ 3^B ≤ 2^H ∧ (H:ℝ) < v * B := by
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨q,hq,hqv⟩ :=
    exists_between (max_lt hvw ((div_lt_iff₀ hlog).mpr hvd))
  obtain ⟨hwq,hd⟩ := max_lt_iff.mp hq
  have hq0 := hw.trans hwq
  have hqd := (div_lt_iff₀ hlog).mp hd
  obtain ⟨r,hr,hR⟩ := h
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨l,hL,hl,hk,hsl,hsd⟩ := (hR.and_eventually ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_linear_exp hr (show 0 < 6*q+2 by positivity)).and
      (((t.atTop_mul_const (sub_pos.mpr hwq)).eventually (eventually_ge_atTop 15)).and
       ((t.atTop_mul_const (sub_pos.mpr hqd)).eventually (eventually_ge_atTop (log 2))))))).exists
  change 15 ≤ (l:ℝ)*(q-w) at hsl
  change log 2 ≤ (l:ℝ)*(q*log 2 - log 3) at hsd
  let B := l+2
  let H := ⌊q*B⌋₊
  have hBl : (B:ℝ) = l+2 := by simp [B]
  have hlo : q*B < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (H:ℝ) ≤ q*B := Nat.floor_le (by positivity)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hB : 0 < B := by dsimp [B]; omega
  refine ⟨B,H,rich_branch ?_,hB,?_,hhi.trans_lt (mul_lt_mul_of_pos_right hqv (by positivity))⟩
  · intro x
    obtain ⟨F,hF,hP⟩ := hL x
    refine ⟨F,?_,?_⟩
    · rw [hBl] at hhi
      have hh : (2:ℝ)*((H:ℝ)+1) < F.card := by
        linarith only [hhi,hk,hF,hl',mul_le_mul_of_nonneg_left hl' hq0.le]
      exact_mod_cast hh
    intro w' hw'
    obtain ⟨hlw,hc,ha⟩ := hP w' hw'
    refine ⟨hlw,?_,ha⟩
    rw [hBl] at hlo
    have hh : (clk w':ℝ)+14 ≤ H := by linarith only [hc,hsl,hlo,hq0]
    exact_mod_cast hh
  · have hh : (3:ℝ)^B ≤ 2^H := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow,hBl]
      rw [hBl] at hlo
      linarith only [hsd,hqd,mul_lt_mul_of_pos_right hlo hlog]
    exact_mod_cast hh

/-- This is the only combinatorial input to the slow stopping statement. -/
def UniformMenuTheorem : Prop :=
  ∀ s d : ℕ, 2 ≤ d → d ≤ s → 3^d < (s-2).choose (d-2) →
    ∀ v : ℝ, (s:ℝ) < v * d → Reserve v

theorem slow_of_menu (menu : UniformMenuTheorem)
    {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    ∀ c : ℝ, c < u/(u * log 2 - log 3) →
      ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
        X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
          Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  refine critical_interval_many_slow ?_ hu he
  intro v hv hG hvd
  obtain ⟨s,d,hd,hs,hdv,hcard⟩ := exists_large_word_set hv hG
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨w,hdw,hwv⟩ := exists_between ((div_lt_iff₀ hd').mpr hdv)
  have hw : 0 < w := lt_of_le_of_lt (by positivity) hdw
  obtain ⟨B,H,h,hB,hdr,hH⟩ :=
    (menu s d hd hs hcard w ((div_lt_iff₀ hd').mp hdw)).branch hw hwv hvd
  exact h.supply hB hdr hH

end Extreme
