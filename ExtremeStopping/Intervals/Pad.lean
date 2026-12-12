import ExtremeStopping.Intervals.Native
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace Extreme

private theorem small_one : ∀ u : Fin 9, ¬3 ∣ u.val →
    ∃ a : Fin 6, 2^(a.val+1)*u.val ≡ 1 [MOD 3] ∧
      ¬ 2^(a.val+1)*u.val ≡ 1 [MOD 9] := by
  decide

private theorem small_two : ∀ u : Fin 27, ¬3 ∣ u.val →
    ∃ a : Fin 12, 2^a.val ≡ u.val [MOD 9] ∧ ¬ 2^a.val ≡ u.val [MOD 27] := by
  decide

private theorem two_nodiv {u s : ℕ} (hu : ¬ 3 ∣ u) : ¬ 3 ∣ 2^s*u := by
  intro h
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp h with h'|h'
  · have hc : Nat.Coprime 3 (2^s) := Nat.Coprime.pow_right _ (by decide)
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc h'
  · exact hu h'

theorem one_pad {u : ℕ} (hu : UnitOdd u) (s : ℕ) :
    ∃ t b : ℕ, s < t ∧ t ≤ s+6 ∧ Segment u b t 1 := by
  let v : Fin 9 := ⟨(2^s*u)%9,Nat.mod_lt _ (by decide)⟩
  have hv : v.val ≡ 2^s*u [MOD 9] := Nat.mod_modEq _ _
  have hw := (hv.dvd_iff (by decide : 3 ∣ 9)).not.mpr (two_nodiv hu.unit)
  obtain ⟨a,ha,hb⟩ := small_one v hw
  let t := a.val+1+s
  have hs : 2 ^ (a.val+1) * v.val ≡ 2 ^ t*u [MOD 9] := by
    unfold t
    rw [pow_add 2 (a.val+1) s, mul_assoc]
    exact hv.mul_left _
  have h3 := (hs.of_dvd (by decide : 3 ∣ 9)).symm.trans ha
  have hp : 1 ≤ 2 ^ t*u := Nat.mul_pos (by positivity) hu.pos
  obtain ⟨b,he⟩ := (Nat.modEq_iff_exists_eq_add hp).mp h3.symm
  refine ⟨t,b,by unfold t; omega,by unfold t; omega,stepSegment (by unfold t; omega)
    (he.trans (add_comm _ _)) ?_⟩
  intro hd
  apply hb
  apply hs.trans
  rw [he]
  obtain ⟨q,rfl⟩ := hd
  rw [← mul_assoc]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

theorem pair_residue {u t : ℕ} (hu : UnitOdd u) (ht : 13 ≤ t) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j=t ∧
      2 ^ t*u ≡ 2 ^ j+3 [MOD 9] ∧ ¬ 2 ^ t*u ≡ 2 ^ j+3 [MOD 27] := by
  let q := 2^(t-12)
  let z := 2^t*u+24
  obtain ⟨c,hc⟩ := lift_inverse 2 (t-12)
  change q*c ≡ 1 [MOD 27] at hc
  have hc' : ¬3 ∣ c := by
    intro h
    have := (hc.dvd_iff (by decide : 3 ∣ 27)).mp (dvd_mul_of_dvd_right h _)
    omega
  have hz : ¬3 ∣ z := by
    have := two_nodiv (s := t) hu.unit
    unfold z
    omega
  let v : Fin 27 := ⟨(c*z)%27,Nat.mod_lt _ (by decide)⟩
  have hv : v.val ≡ c*z [MOD 27] := Nat.mod_modEq _ _
  have hw : ¬3 ∣ v.val := by
    rw [hv.dvd_iff (by decide : 3 ∣ 27), (by decide : Nat.Prime 3).dvd_mul]
    exact not_or.mpr ⟨hc',hz⟩
  obtain ⟨a,ha,hb⟩ := small_two v hw
  let i := 12-a.val
  let j := t-12+a.val
  have he : 2 ^ j ≡ z [MOD 9] := by
    rw [show 2 ^ j = q*2^a.val from pow_add _ _ _]
    apply (ha.mul_left q).trans
    apply ((hv.mul_left q).of_dvd (by decide : 9 ∣ 27)).trans
    rw [← mul_assoc]
    simpa only [one_mul] using (hc.mul_right z).of_dvd (by decide : 9 ∣ 27)
  have hf : ¬ 2 ^ j ≡ z [MOD 27] := by
    intro h
    apply hb
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 27 q from
      Nat.Coprime.pow_right _ (by decide))
    rw [← show 2 ^ j = q * 2 ^ a.val from pow_add _ _ _]
    apply h.trans
    apply Nat.ModEq.trans _ (hv.mul_left q).symm
    rw [← mul_assoc]
    simpa only [one_mul] using (hc.mul_right z).symm
  refine ⟨i,j,by unfold i; omega,by unfold j; omega,by unfold i j; omega,?_,?_⟩
  · apply Nat.ModEq.trans _ (he.add_right 3).symm
    unfold z Nat.ModEq
    omega
  · intro he'
    apply hf
    apply Nat.ModEq.add_right_cancel' 3
    apply he'.symm.trans
    unfold z Nat.ModEq
    omega

theorem two_pad {u t : ℕ} (hu : UnitOdd u) (ht : 13 ≤ t) :
    ∃ b : ℕ, Segment u b t 2 := by
  obtain ⟨i,j,hi,hj,rfl,he,hf⟩ := pair_residue hu ht
  rw [Nat.add_comm i j, pow_add 2, mul_assoc] at he hf
  have hhi : 2^i*u ≡ 1 [MOD 3] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime 3 (2 ^ j) from Nat.Coprime.pow_right _ (by decide))
    rw [mul_one]
    exact (he.of_dvd (by decide : 3 ∣ 9)).trans Nat.add_modEq_right
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add
    (show 1 ≤ 2 ^ i*u from Nat.mul_pos (by positivity) hu.pos)).mp hhi.symm
  rw [hz, mul_add, mul_one, mul_left_comm (2^j) 3] at he hf
  have hjz : 2^j*z ≡ 1 [MOD 3] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    exact Nat.ModEq.add_left_cancel' _ he
  have hu' : ¬3 ∣ z := by
    intro hd
    have := (hjz.dvd_iff (dvd_refl 3)).mp (dvd_mul_of_dvd_right hd _)
    omega
  have h1 := stepSegment hi (hz.trans (add_comm _ _)) hu'
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_exists_eq_add
    (show 1 ≤ 2 ^ j*z from Nat.mul_pos (by positivity) h1.live.pos)).mp hjz.symm
  have hv : ¬3 ∣ b := by
    rintro ⟨k,hk⟩
    apply hf
    apply Nat.ModEq.add_left (2^j)
    rw [hb,hk,show 3*(1+3*(3*k)) = 3+27*k by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  exact ⟨b,h1.append (stepSegment hj (hb.trans (add_comm _ _)) hv)⟩

theorem pad_many {u t r : ℕ} (hu : UnitOdd u) (ht : 6*r+13 ≤ t) :
    ∃ b : ℕ, Segment u b t (r+2) := by
  induction r generalizing u t with
  | zero => exact two_pad hu (by omega)
  | succ r ih =>
    obtain ⟨s,z,_,hs,hp⟩ := one_pad hu 0
    obtain ⟨b,hq⟩ := ih (u := z) (t := t-s) hp.live (by omega)
    exact ⟨b, by simpa [Nat.add_sub_of_le (by omega : s ≤ t), Nat.add_comm 1] using hp.append hq⟩

end Extreme
