import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import ExtremeStopping.Intervals.Step

open Filter Real
namespace Extreme

/-- A rational logarithmic ratio would identify a positive power of 2 with
an odd natural number. -/
theorem logThree_div_logTwo_irrational : Irrational (log 3 / log 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hq
  have hmul : (q.num : ℝ) * log 2 = log 3 * q.den :=
    (div_eq_div_iff hd.ne' h2.ne').mp hq
  have hp : (0 : ℝ) < q.num := (mul_pos_iff_of_pos_right h2).mp
    (hmul.symm ▸ mul_pos h3 hd : 0 < (q.num : ℝ) * log 2)
  have hp' : 0 < q.num := by exact_mod_cast hp
  have hcast : (q.num.toNat : ℝ) = q.num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  have heq : (2 : ℝ)^q.num.toNat = (3 : ℝ)^q.den := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_pow, log_pow, hcast, hmul, mul_comm]
  have heq' : (2 : ℕ)^q.num.toNat = (3 : ℕ)^q.den := by exact_mod_cast heq
  have heven : Even ((2 : ℕ)^q.num.toNat) := Nat.even_pow.mpr ⟨by decide, by omega⟩
  rw [heq'] at heven
  exact Nat.not_even_iff_odd.mpr ((by decide : Odd (3 : ℕ)).pow) heven

private theorem small_step {a : ℝ} (ha : 0 < a) :
    ∃ u w : ℤ, 0 < (u : ℝ) * log 3 + (w : ℝ) * log 2 ∧
      (u : ℝ) * log 3 + (w : ℝ) * log 2 < a / 4 := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr logThree_div_logTwo_irrational
  obtain ⟨d, hd', hpos, htop⟩ := hd.exists_between (show 0 < a / 4 by positivity)
  obtain ⟨u, w, e⟩ := AddSubgroup.mem_closure_pair.mp hd'
  rw [zsmul_eq_mul, zsmul_eq_mul] at e
  exact ⟨u, w, e.symm ▸ hpos, e.symm ▸ htop⟩

private theorem floor_move {k i : ℤ} {K J : ℝ} (hK : |(k : ℝ)| ≤ K)
    (hJ : |(i : ℝ)| ≤ J) (x : ℝ) :
    |((⌊x⌋ + k*i : ℤ) : ℝ) - x| ≤ 1 + K * J := by
  have hf : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  push_cast
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add hf ?_)
  rw [abs_mul]
  exact mul_le_mul hK hJ (abs_nonneg _) ((abs_nonneg _).trans hK)

/-- A single small positive lattice step suffices: round both clocks, then
correct the bounded phase error by a uniformly bounded integer multiple. -/
theorem bounded_pair_shift {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t y : ℝ, ∃ m n : ℤ,
      |(m : ℝ) - t| ≤ C ∧ |(n : ℝ) - y| ≤ C ∧
      (y * log 2 - t * log 3) + a / 4 < (n : ℝ) * log 2 - (m : ℝ) * log 3 ∧
      (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ (y * log 2 - t * log 3) + a / 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨u,w,hd,hd'⟩ := small_step ha
  let d := (u : ℝ) * log 3 + (w : ℝ) * log 2
  change 0 < d at hd
  change d < a / 4 at hd'
  let R := a/2 + log 2 + log 3
  have hR : 0 < R := by unfold R; positivity
  let K := R/d + 1
  have hK : 0 < K := by unfold K; positivity
  let J := |(u : ℝ)| + |(w : ℝ)|
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨1 + K*J, by positivity, ?_⟩
  intro t y
  let r := (y * log 2 - t * log 3) + a/2 -
    ((⌊y⌋ : ℝ)*log 2 - (⌊t⌋ : ℝ)*log 3)
  have hlo : -R ≤ r := by
    dsimp [r,R]
    linarith only [ha, h2, mul_le_mul_of_nonneg_right (Int.floor_le y) h2.le,
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one t) h3]
  have hhi : r ≤ R := by
    dsimp [r,R]
    linarith only [h3, mul_le_mul_of_nonneg_right (Int.floor_le t) h3.le,
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one y) h2]
  let k := ⌊r/d⌋
  have hkd : (k : ℝ)*d ≤ r := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hkd' : r < ((k : ℝ) + 1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have hk : |(k : ℝ)| ≤ K := by
    rw [abs_le]
    dsimp [K]
    constructor
    · have hl : -(R / d) ≤ r / d := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hlo hd.le
      linarith only [hl, show r/d < (k : ℝ)+1 from Int.lt_floor_add_one _]
    · linarith only [(le_div_iff₀ hd).mpr (hkd.trans hhi)]
  have hu : |((-u : ℤ) : ℝ)| ≤ J := by
    rw [Int.cast_neg, abs_neg]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hw : |(w : ℝ)| ≤ J := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨⌊t⌋ + k*(-u), ⌊y⌋ + k*w, floor_move hk hu t, floor_move hk hw y, ?_, ?_⟩
  · push_cast
    dsimp [r,d] at hkd' hd'
    linarith only [hkd', hd']
  · push_cast
    dsimp [r,d] at hkd
    linarith only [hkd]

/-- Specialize to a fixed ray in the two-clock plane. -/
theorem bounded_clock_shift (v : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ m n : ℤ,
      |(m : ℝ) - t| ≤ C ∧ |(n : ℝ) - v*t| ≤ C ∧
      (v * log 2 - log 3) * t + a / 4 < (n : ℝ) * log 2 - (m : ℝ) * log 3 ∧
      (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ (v * log 2 - log 3) * t + a / 2 := by
  obtain ⟨C,hC,hs⟩ := bounded_pair_shift ha
  refine ⟨C,hC,?_⟩
  intro t
  rw [show (v*log 2-log 3)*t = v*t*log 2-t*log 3 by ring]
  exact hs t (v*t)

/-- Pass from a clock estimate with a fixed relative loss to the desired
multiplicative interval; the margin on each end is in log coordinates. -/
private theorem clock_interval {A X : ℝ} (hA : 1 < A) (hX : 0 < X)
    {m n b : ℕ} (hb : 0 < b)
    (hlo : log X + log A / 4 < (n : ℝ) * log 2 - (m : ℝ) * log 3)
    (hhi : (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ log X + log A / 2)
    (hl : (1 - (1 - exp (-(log A / 4)))) * (2 : ℝ)^n ≤ (b : ℝ)*3^m)
    (hu : (b : ℝ)*3^m ≤ (2 : ℝ)^n) :
    X ≤ (b : ℝ) ∧ (b : ℝ) < A * X ∧ log (b : ℝ) ≤ log X + log A := by
  have hp : 0 < (b : ℝ) := by positivity
  have ha : 0 < A := by linarith
  rw [sub_sub_cancel] at hl
  have hl' := log_le_log (by positivity) hl
  have hu' := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow,
    log_mul hp.ne' (by positivity), log_pow] at hl'
  rw [log_mul hp.ne' (by positivity), log_pow, log_pow] at hu'
  have h := log_pos hA
  have hup : log (b : ℝ) < log X + log A := by linarith only [hu', hhi, h]
  refine ⟨(log_le_log_iff hX hp).mp ?_, (log_lt_log_iff hp (by positivity)).mp ?_, hup.le⟩
  · linarith only [hl', hlo]
  · rw [log_mul ha.ne' hX.ne', add_comm]; exact hup

/-- Turn the uniform integer shifts into simultaneous natural clocks on
a full tail of *real* starting scales. -/
private theorem eventual_clocks {v g a ε c : ℝ} (N : ℕ)
    (hgdef : g = v * log 2 - log 3) (hg : 0 < g) (hv : 0 < v)
    (ha : 0 < a) (hε : 0 < ε) (hc : c < v/g) :
    ∀ᶠ X : ℝ in atTop, ∃ m n : ℕ, N ≤ m ∧
      |(n : ℝ) - v*m| ≤ ε*m ∧ log X / g / 2 ≤ (m : ℝ) ∧
      c * (log X + a) < (n : ℝ) ∧
      log X + a/4 < (n : ℝ) * log 2 - (m : ℝ) * log 3 ∧
      (n : ℝ) * log 2 - (m : ℝ) * log 3 ≤ log X + a/2 := by
  obtain ⟨C,hC,happrox⟩ := bounded_clock_shift v ha
  have hgap : 0 < v - c*g := sub_pos.mpr ((lt_div_iff₀ hg).mp hc)
  have ht : Tendsto (fun X => log X / g) atTop atTop := tendsto_log_atTop.atTop_div_const hg
  filter_upwards [ht.eventually (eventually_ge_atTop (2*C + (N : ℝ))),
    (ht.atTop_mul_const hv).eventually (eventually_ge_atTop C),
    (ht.atTop_mul_const hε).eventually (eventually_ge_atTop ((1 + v)*C + ε*C)),
    (ht.atTop_mul_const hgap).eventually (eventually_gt_atTop (C+c*a))]
    with X htm htn hte htc
  let t := log X / g
  change 2*C + (N : ℝ) ≤ t at htm
  change C ≤ t*v at htn
  change (1 + v)*C + ε*C ≤ t*ε at hte
  change C + c*a < t*(v-c*g) at htc
  have htX : g*t = log X := mul_div_cancel₀ _ hg.ne'
  obtain ⟨m,n,hm,hn,hlo,hhi⟩ := happrox t
  rw [← hgdef, htX] at hlo hhi
  rw [abs_le] at hm hn
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmN : (N : ℝ) ≤ m := by linarith only [htm, hm.1, hC]
  have hm0 : 0 ≤ m := by exact_mod_cast hN.trans hmN
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by linarith only [hn.1, htn]
    exact_mod_cast this
  have em : (m.toNat : ℝ) = m := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have en : (n.toNat : ℝ) = n := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  refine ⟨m.toNat, n.toNat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (N : ℝ) ≤ m.toNat := by rwa [em]
    exact_mod_cast this
  · rw [em, en, abs_le]
    have he := mul_le_mul_of_nonneg_left hm.1 hε.le
    constructor
    · linarith only [hn.1, he, hte, mul_le_mul_of_nonneg_left hm.2 hv.le]
    · linarith only [hn.2, he, hte, mul_le_mul_of_nonneg_left hm.1 hv.le]
  · rw [em]
    change t / 2 ≤ (m : ℝ)
    linarith only [hm.1, htm, hN]
  · rw [en, ← htX]
    linarith only [hn.1, htc]
  · rwa [en, em]
  · rwa [en, em]

/-- Analytic consequence of a uniform exact two-clock inverse supply at 1.
The input hypothesis is deliberately explicit; no inverse-tree estimate is
hidden in the definitions of the clocks. -/
theorem every_interval_many_slow (v : ℝ) (hv : v * log 2 > log 3)
    (supply : ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
        |(n : ℝ) - v*m| ≤ ε*m →
        ∃ s : Finset ℕ, exp (δ*m) ≤ (s.card : ℝ) ∧
          ∀ b ∈ s, 0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ First b 1 n ∧
            (1 - η)*(2 : ℝ)^n ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n) :
    ∀ c : ℝ, c < v/(v * log 2 - log 3) →
      ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
        X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
          Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  intro c hc
  let g := v * log 2 - log 3
  have hg : 0 < g := sub_pos.mpr hv
  have hv' : 0 < v := (mul_pos_iff_of_pos_right (log_pos (by norm_num : (1:ℝ)<2))).mp
    (lt_trans (log_pos (by norm_num : (1:ℝ)<3)) hv)
  have hc' : max c 0 < v/g := max_lt hc (div_pos hv' hg)
  obtain ⟨ε,hε,δ,hδ,hs⟩ := supply
  refine ⟨δ / (2*g), by positivity, ?_⟩
  intro A hA
  have ha : 0 < log A := log_pos hA
  have hη : 0 < 1 - exp (-(log A / 4)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs _ hη)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventual_clocks N rfl hg hv' ha hε hc'] with X hX hcl
  obtain ⟨m,n,hm,hdiff,hhalf,hslow,hlo,hhi⟩ := hcl
  obtain ⟨s,hsize,hs'⟩ := hN m hm n hdiff
  refine ⟨s, ?_, ?_⟩
  · rw [rpow_def_of_pos hX]
    apply le_trans _ hsize
    apply exp_le_exp.mpr
    calc
      log X * (δ / (2*g)) = δ * (log X / g / 2) := by
        rw [div_div, ← mul_div_assoc, ← mul_div_assoc, mul_comm (log X) δ, mul_comm (2:ℝ) g]
      _ ≤ δ * (m : ℝ) := mul_le_mul_of_nonneg_left hhalf hδ.le
  · intro b hb
    obtain ⟨hpos,ho,hnd,hfirst,hl,hu⟩ := hs' b hb
    obtain ⟨hl',hu',hlog⟩ := clock_interval hA hX hpos hlo hhi hl hu
    refine ⟨hl', hu', ho, hnd, n, hfirst, ?_⟩
    have hlog0 : 0 ≤ log (b : ℝ) := log_nonneg (by exact_mod_cast hpos)
    calc
      c * log (b : ℝ) ≤ max c 0 * log (b : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
      _ ≤ max c 0 * (log X + log A) :=
        mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
      _ < (n : ℝ) := hslow

end Extreme
