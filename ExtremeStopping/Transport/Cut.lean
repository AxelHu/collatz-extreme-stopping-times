import ExtremeStopping.Transport.Price

/-! # A common proportional cut with ample separation -/

namespace Extreme
open Real Filter
noncomputable section

def ratio (L : ℕ) := 2*(L+2)

theorem ratio_one (L : ℕ) : (1:ℝ) ≤ ratio L := by
  exact_mod_cast (show 1 ≤ ratio L by unfold ratio; omega)

theorem ratio_pos (L : ℕ) : 0 < (ratio L:ℝ) := zero_lt_one.trans_le (ratio_one L)

structure Cut (d L N m : ℕ) where
  b : ℕ
  h : ℕ
  eq : m = d*b + d*h
  large : N ≤ d*b
  lo : d*b ≤ d*h
  hi : d*h ≤ ratio L*(d*b)
  separate : L*b ≤ d*h

theorem cut_exists {d : ℕ} (hd : 0 < d) (L N m : ℕ)
    (h : d*((N+1)*(L+2)) ≤ m) (hv : d ∣ m) : Nonempty (Cut d L N m) := by
  obtain ⟨t,rfl⟩ := hv
  let b := t/(L+2)
  have he : N+1 ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < L+2)).mpr
    (Nat.le_of_mul_le_mul_left h hd)
  have ht : b*(L+2) ≤ t := Nat.div_mul_le_self _ _
  have hu : t < (b+1)*(L+2) := by
    have hh := Nat.div_add_mod t (L+2)
    have hi := Nat.mod_lt t (by omega : 0 < L+2)
    rw [mul_comm] at hh
    rw [Nat.add_mul,one_mul]
    unfold b
    omega
  have hbt : b ≤ t := by nlinarith only [ht, Nat.zero_le (b*L)]
  have ht' : t ≤ ratio L*b := by
    have hh := Nat.mul_le_mul_right (L+2) (show b+1 ≤ 2*b by omega)
    unfold ratio
    nlinarith only [hu,hh]
  have ht₂ : b ≤ t-b := by
    have : 2*b ≤ t := by nlinarith only [ht,Nat.zero_le (b*L)]
    omega
  have htb : L*b ≤ t-b := by
    have : L*b+b ≤ t := by nlinarith only [ht,Nat.zero_le b]
    omega
  refine ⟨⟨b,t-b,?_,?_,Nat.mul_le_mul_left _ ht₂,?_,?_⟩⟩
  · rw [←mul_add,Nat.add_sub_of_le hbt]
  · exact (show N ≤ b by omega).trans (Nat.le_mul_of_pos_left _ hd)
  · rw [mul_left_comm (ratio L)]
    exact Nat.mul_le_mul_left d ((Nat.sub_le _ _).trans ht')
  · exact htb.trans (Nat.le_mul_of_pos_left _ hd)

theorem power_cut {s t : ℕ} (h : s ≤ t) : 2^s ≤ 3^t :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 3) s).trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) h)

theorem choose_small {A e : ℝ} (ha : 0 < A) (he : 0 < e) (L : ℕ) :
    ∃ r : ℝ, 0 < r ∧ 20*r*(ratio L:ℝ) ≤ e ∧ 20*r*(ratio L:ℝ) ≤ A := by
  have h := ratio_pos L
  refine ⟨min e A/(20*ratio L),by positivity,?_⟩
  have eq : 20*(min e A/(20*ratio L))*(ratio L:ℝ) = min e A := by
    field_simp
  rw [eq]
  exact ⟨min_le_left _ _,min_le_right _ _⟩

theorem small_right {e r : ℝ} {L : ℕ} (hr : 0 < r) (he : 20*r*(ratio L:ℝ) ≤ e) :
    20*r ≤ e := (le_mul_of_one_le_right (by positivity) (ratio_one L)).trans he

theorem small_both {e r : ℝ} {L l n : ℕ} (h : n ≤ ratio L*l)
    (hr : 0 < r) (he : 20*r*(ratio L:ℝ) ≤ e) : 20*r*n ≤ e*l := by
  have h' : (n:ℝ) ≤ ratio L * (l:ℝ) := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ 20*r by positivity),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) l)]

end
end Extreme
