import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ExtremeStopping.Intervals.Octave

open Real Filter Finset
open scoped Topology

namespace Extreme

noncomputable def G (v : ℝ) : ℝ := v*log v - (v-1)*log (v-1)

/-- For N = floor(v*D), the D-th term is a mode in
(1+(v-1))^N. This gives the precise lower estimate without Stirling. -/
private theorem weight_bound {v : ℝ} (hv : 1 < v) {D N : ℕ} (hDN : D ≤ N)
    (hl : (N : ℝ) ≤ v*D) (hu : v*D < (N : ℝ)+1) :
    v ^ N ≤ ((N : ℝ)+1) * ((v-1)^(N-D) * (N.choose D : ℝ)) := by
  have hp : 0 < v - 1 := sub_pos.mpr hv
  have hv0 : 0 < v := lt_trans zero_lt_one hv
  let f := fun j : ℕ => (v-1)^(N-j) * (N.choose j : ℝ)
  have fnn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have recu (j : ℕ) (hj : j < N) :
      f (j+1) * (((j : ℝ)+1)*(v-1)) = f j * ((N : ℝ) - j) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at hc
    dsimp [f]
    rw [show N-j = N-(j+1)+1 by omega, pow_succ]
    calc
      _ = (v-1)^(N-(j+1)) * (v-1) * ((N.choose (j+1) : ℝ) * (j+1)) := by ring
      _ = _ := by rw [hc]; simp only [mul_assoc]
  have left (j : ℕ) (hj : j ≤ D) : f j ≤ f D := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (hi.trans_le hDN)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (i:ℝ)+1 ≤ D := by exact_mod_cast hi
      linarith only [hu, mul_le_mul_of_nonneg_left h hv0.le]
  have right (j : ℕ) (hj : D ≤ j) (hjN : j ≤ N) : f j ≤ f D := by
    induction hj with
    | refl => exact le_rfl
    | @step i hi ih =>
      refine le_trans ?_ (ih (by omega))
      apply (mul_le_mul_iff_left₀ (show 0 < ((i:ℝ)+1)*(v-1) by positivity)).mp
      rw [recu i (by omega)]
      apply mul_le_mul_of_nonneg_left _ (fnn _)
      have h : (D:ℝ) ≤ i := by exact_mod_cast hi
      linarith only [hl, hv, mul_le_mul_of_nonneg_left h hv0.le]
  calc
    v ^ N = (1 + (v-1))^N := by rw [add_sub_cancel]
    _ = ∑ j ∈ range (N+1), f j := by rw [add_pow]; simp only [one_pow, one_mul, f]
    _ ≤ ∑ _j ∈ range (N+1), f D := by
      apply sum_le_sum
      intro j hj
      rcases le_total j D with h|h
      · exact left _ h
      · exact right _ h (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- One finite block with clock strictly below v and more than
one word per ternary residue on average. All losses are explicit. -/
theorem exists_large_word_set {v : ℝ} (hv : 1 < v) (hG : log 3 < G v) :
    ∃ s d : ℕ, 2 ≤ d ∧ d ≤ s ∧ (s : ℝ) < v*d ∧ 3^d < (s-2).choose (d-2) := by
  have hv0 := lt_trans zero_lt_one hv
  have hv1 : 0 < v-1 := sub_pos.mpr hv
  let η := (G v - log 3)/2
  have hη : 0 < η := by dsimp [η]; linarith only [hG]
  let E := log v - log (v-1)
  have hE : 0 < E := sub_pos.mpr (log_lt_log hv1 (by linarith))
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 ((E + log (v+1) + 2*log 3 - log η)/η))
  obtain ⟨hD0,hD'⟩ := max_lt_iff.mp hD
  have hD1 : (1 : ℝ) ≤ D := by
    have : 0 < D := by exact_mod_cast hD0
    exact_mod_cast this
  have hbig := (div_lt_iff₀ hη).mp hD'
  let N := ⌊v*D⌋₊
  have hl : (N : ℝ) ≤ v*D := Nat.floor_le (by positivity)
  have hu : v*D < (N : ℝ)+1 := Nat.lt_floor_add_one _
  have hDN : D ≤ N := Nat.le_floor (le_mul_of_one_le_left hD0.le hv.le)
  have hch : (0 : ℝ) < N.choose D := by exact_mod_cast Nat.choose_pos hDN
  have hb := log_le_log (by positivity) (weight_bound hv hDN hl hu)
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) hch.ne', log_pow, Nat.cast_sub hDN] at hb
  have hr : (D : ℝ)*G v ≤ N*log v - ((N : ℝ)-D)*log (v-1) + E := by
    have hmul := mul_le_mul_of_nonneg_right hu.le hE.le
    dsimp [G,E] at hmul ⊢
    linarith only [hmul]
  have hn : log ((N : ℝ)+1) ≤ log (v+1) + log D := by
    rw [← log_mul (by positivity) hD0.ne']
    apply log_le_log (by positivity)
    linarith only [hl, hD1]
  have hd := log_le_sub_one_of_pos (mul_pos hD0 hη)
  rw [log_mul hD0.ne' hη.ne'] at hd
  have hdG : (D : ℝ) * G v = D*log 3 + 2*(D*η) := by dsimp [η]; ring
  have hch' : (3 : ℝ)^(D+2) < N.choose D := by
    apply (log_lt_log_iff (by positivity) hch).mp
    rw [log_pow, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hr, hb, hn, hd, hdG, hbig]
  refine ⟨N+2,D+2, by omega, by omega, ?_, ?_⟩
  · push_cast
    linarith only [hl, hv]
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact_mod_cast hch'

theorem continuous_G : Continuous G :=
  continuous_mul_log.sub (continuous_mul_log.comp (continuous_id'.sub continuous_const))

theorem strictMonoOn_G : StrictMonoOn G (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) continuous_G.continuousOn
  intro x hx
  have h1 : 1 < x := interior_subset hx
  have h0 := lt_trans zero_lt_one h1
  have hm := sub_pos.mpr h1
  have hdiff : HasDerivAt G (log x + 1 - (log (x-1) + 1)*1) x :=
    (hasDerivAt_mul_log h0.ne').sub
      (HasDerivAt.comp (h := fun y : ℝ => y - 1) (h₂ := fun y : ℝ => y*log y)
        x (hasDerivAt_mul_log hm.ne') ((hasDerivAt_id' x).sub_const 1))
  rw [hdiff.deriv]
  linarith only [log_lt_log hm (show x-1 < x by linarith)]

private theorem G_two_gt : log 3 < G 2 := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 3)
    (by norm_num : (3:ℝ) < 2^(2:ℕ))
  rw [log_pow, Nat.cast_ofNat] at h
  norm_num [G]
  exact h

theorem existsUnique_critical : ∃! v : ℝ, 1 < v ∧ G v = log 3 := by
  have h : G 1 < log 3 := by simpa [G] using log_pos (by norm_num : (1:ℝ) < 3)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    continuous_G.continuousOn (show log 3 ∈ Set.Icc (G 1) (G 2) from ⟨h.le, G_two_gt.le⟩)
  have hv1 : 1 < v := lt_of_le_of_ne hv.1 (by intro e; rw [← e] at he; exact h.ne he)
  refine ⟨v, ⟨hv1, he⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact strictMonoOn_G.injOn hw hv1 (hw'.trans he.symm)

/-- Strictly positive critical drift. The only equality case in the
binary entropy bound G(v) ≤ v log 2 is v = 2. -/
theorem critical_drift {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    u * log 2 > log 3 := by
  have hu0 := lt_trans zero_lt_one hu
  have hu1 := sub_pos.mpr hu
  have h2 : u ≠ 2 := by
    intro h
    rw [h] at he
    exact G_two_gt.ne he.symm
  have hp : 0 < u/2 := by positivity
  have hfirst := log_lt_sub_one_of_pos hp (by intro e; exact h2 (by linarith))
  have hsecond := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hp hu1)) hu1.le
  rw [mul_sub, mul_div_cancel₀ _ hu1.ne', mul_one, log_div hp.ne' hu1.ne'] at hsecond
  rw [log_div hu0.ne' (by norm_num)] at hfirst hsecond
  unfold G at he
  linarith only [hfirst,hsecond,he]

/-- The admissible clock can be chosen arbitrarily close from the right,
even for a strict target very near the critical constant. -/
theorem above_critical {u c B : ℝ} (hu : 1 < u) (he : G u = log 3)
    (hc : c < u / (u*log 2 - log 3)) (hB : u < B) :
    ∃ v : ℝ, u < v ∧ v < B ∧ log 3 < G v ∧ v * log 2 > log 3 ∧
      c < v / (v * log 2 - log 3) := by
  have hu' := critical_drift hu he
  have hpos := (lt_div_iff₀ (sub_pos.mpr hu')).mp hc
  have hfun : Continuous (fun x : ℝ => x - c*(x * log 2 - log 3)) :=
    continuous_id'.sub (continuous_const.mul ((continuous_id'.mul continuous_const).sub
      continuous_const))
  have hnear : ∀ᶠ v : ℝ in 𝓝[>] u, 0 < v - c*(v * log 2 - log 3) :=
    (hfun.continuousAt (x := u)).continuousWithinAt.eventually (lt_mem_nhds (sub_pos.mpr hpos))
  have htop : ∀ᶠ v : ℝ in 𝓝[>] u, v < B := nhdsWithin_le_nhds (gt_mem_nhds hB)
  have hlow : ∀ᶠ v : ℝ in 𝓝[>] u, u < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hvB,hv'⟩ := (hlow.and (htop.and hnear)).exists
  have hvG : log 3 < G v := he ▸ strictMonoOn_G hu (hu.trans hv) hv
  have hvd := hu'.trans (mul_lt_mul_of_pos_right hv (log_pos (by norm_num : (1:ℝ)<2)))
  exact ⟨v,hv,hvB,hvG,hvd,(lt_div_iff₀ (sub_pos.mpr hvd)).mpr (sub_pos.mp hv')⟩

/-- The conditional critical-constant conclusion. Only the exact inverse
supply remains as input, in the same form as in every_interval_many_slow. -/
theorem critical_interval_many_slow
    (supply : ∀ v : ℝ, 1 < v → log 3 < G v → log 3 < v * log 2 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
          |(n : ℝ) - v*m| ≤ ε*m →
          ∃ s : Finset ℕ, exp (δ*m) ≤ (s.card : ℝ) ∧
            ∀ b ∈ s, 0 < b ∧ Odd b ∧ ¬ 3 ∣ b ∧ First b 1 n ∧
              (1 - η)*(2 : ℝ)^n ≤ (b : ℝ)*3^m ∧ (b : ℝ)*3^m ≤ (2 : ℝ)^n)
    {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    ∀ c : ℝ, c < u/(u * log 2 - log 3) →
      ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
        X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
          Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) := by
  intro c hc
  obtain ⟨v,hv,_,hvG,hvd,hcv⟩ := above_critical hu he hc (lt_add_one u)
  exact every_interval_many_slow v hvd (supply v (hu.trans hv) hvG hvd) c hcv

end Extreme
