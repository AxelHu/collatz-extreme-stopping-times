import ExtremeStopping.Inverse.Lift

/-!
# Adaptive changes of the first two letters
The cost-preserving change acts on the output at every precision by a
translation independent of the hidden base word. The trigger change preserves
the current block only.
-/
namespace Extreme

def pair (b : Letter) (w : Word) (Q k : ℕ) : Word :=
  ⟨k, false⟩ :: ⟨b.k + (Q - k), b.e⟩ :: w

theorem pair_clk {Q k : ℕ} (h : k ≤ Q) (b : Letter) (w : Word) :
    clk (pair b w Q k) = 1 + cost b + clk w + 2 * Q := by
  simp only [pair, clk_cons, cost, tailCost, Bool.toNat_false]
  omega

@[simp] theorem pair_length (b : Letter) (w : Word) (Q k : ℕ) :
    (pair b w Q k).length = w.length + 2 := rfl

theorem pair_injective {b c : Letter} {w v : Word} {Q k : ℕ}
    (h : pair b w Q k = pair c v Q k) : b = c ∧ w = v := by
  rcases b with ⟨i,e⟩
  rcases c with ⟨j,f⟩
  simpa [pair, and_assoc] using h

theorem pair_bias (b : Letter) (w : Word) (Q k : ℕ) :
    bias (pair b w Q k) = 2 ^ (1 + cost b + clk w + 2 * (Q-k)) + 3 * bias (b::w) := by
  simp only [pair, bias_cons, clk_cons, cost, tailCost, Bool.toNat_false]
  congr 2
  omega

theorem pair_trigger_iff (b : Letter) (w : Word) (x : ℕ) :
    Legal (pair b w (3^(w.length+2)) 0) x ↔ Legal (pair b w 0 0) x := by
  let s := 1 + cost b + clk w
  have he : 2 ^ (s + 2 * 3 ^ (w.length + 2)) ≡ 2 ^ s [MOD 3 ^ (w.length + 2+1)] := by
    rw [pow_add 2 s]
    simpa only [mul_one] using (lift_order (w.length+2)).mul_left (2^s)
  unfold Legal Link
  simp only [pair_length, pair_clk (Nat.zero_le _), pair_bias, Nat.sub_zero,
    Nat.mul_zero, Nat.add_zero]
  have hu := (he.add_right (3 * bias (b::w))).add_right (3^(w.length+2) * (1+0))
  have hv := he.mul_right (1+3*x)
  simp only [Nat.add_zero] at hu
  exact ⟨fun h => hv.symm.trans (h.trans hu),fun h => hv.trans (h.trans hu.symm)⟩

def delta (r k : ℕ) : ℕ := (4 ^ (3 ^ r-k) - 1) / 3

theorem delta_pow (r k : ℕ) :
    1 + 3 * delta r k = 4 ^ (3 ^ r-k) := by
  have h : 4 ^ (3 ^ r-k) ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (3 ^ r-k)
  have hu : 1 ≤ 4 ^ (3 ^ r-k) := Nat.one_le_pow _ _ (by decide)
  have hd := (Nat.modEq_iff_dvd' hu).mp h.symm
  unfold delta
  rw [Nat.mul_div_cancel' hd, Nat.add_sub_of_le hu]

theorem delta_inv {r k : ℕ} (hk : k ≤ 3 ^ r) :
    4 ^ k * (1 + 3 * delta r k) ≡ 1 [MOD 3 ^ (r+1)] := by
  rw [delta_pow, ← pow_add, Nat.add_sub_of_le hk]
  exact lift_four.mpr (dvd_refl _)

theorem delta_onto {r t : ℕ} :
    ∃ k : ℕ, k < 3 ^ r ∧ delta r k ≡ t [MOD 3 ^ r] := by
  have hinj : Function.Injective (fun k : Fin (3 ^ r) =>
    (⟨delta r k.val % 3 ^ r,Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ r))) := by
    intro i j h
    have hd : delta r i.val ≡ delta r j.val [MOD 3 ^ r] := congrArg Fin.val h
    have he := (hd.mul_left' 3).add_left 1
    rw [delta_pow, delta_pow, ← pow_succ'] at he
    have hs := lift_distinct.mp he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    rcases Nat.lt_trichotomy (3 ^ r - i.val) (3 ^ r - j.val) with h'|h'|h'
    · have := hs.add_le_of_lt h'
      omega
    · omega
    · have := hs.symm.add_le_of_lt h'
      omega
  obtain ⟨k,h⟩ := Finite.surjective_of_injective hinj
    ⟨t % 3 ^ r,Nat.mod_lt _ (by positivity)⟩
  exact ⟨k.val,k.isLt, (Nat.mod_modEq _ _).symm.trans
    (show delta r k.val % 3 ^ r ≡ t [MOD 3 ^ r] from
      by rw [show delta r k.val % 3 ^ r = t % 3 ^ r from congrArg Fin.val h]
         exact Nat.mod_modEq _ _)⟩

theorem delta_coherent {d r k : ℕ} (hdr : d ≤ r) (hk : k ≤ 3 ^ d) :
    delta r k ≡ delta d k [MOD 3 ^ d] := by
  have hq := Nat.pow_le_pow_right (by decide : 0 < 3) hdr
  have h := (delta_inv (hk.trans hq)).of_dvd
    (Nat.pow_dvd_pow _ (Nat.succ_le_succ hdr))
  have hc : Nat.Coprime (3 ^ (d+1)) (4 ^ k) := Nat.Coprime.pow _ _ (by decide)
  have he := Nat.ModEq.cancel_left_of_coprime hc (h.trans (delta_inv hk).symm)
  rw [pow_succ'] at he
  exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' 1 he)

theorem Link.correct {b : Letter} {w : Word} {Q k x y n : ℕ} (hk : k ≤ Q)
    (hK : k ≤ 3 ^ (w.length+2+n)) (h : Link (pair b w Q 0) x n y) :
    Link (pair b w Q k) (x+delta (w.length+2+n) k) n y := by
  let a := 2 ^ (1 + cost b + clk w + 2 * (Q-k))
  have hi : 2 ^ (1 + cost b + clk w + 2 * Q) = a * 4 ^ k := by
    change 2 ^ _ = a * (2 ^ 2) ^ k
    unfold a
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  unfold Link at h ⊢
  simp only [pair_length, pair_clk (Nat.zero_le _), pair_bias, Nat.sub_zero, hi] at h
  simp only [pair_length, pair_clk hk, pair_bias, hi]
  rw [mul_add (a * 4^k) 1, mul_one, add_assoc (a * 4^k)] at h
  have hc := Nat.ModEq.add_left_cancel' _ h
  have hd := (delta_inv hK).mul_left a
  rw [mul_one, ← mul_assoc] at hd
  rw [show 1 + 3 * (x + delta (w.length + 2 + n) k)
      = 1 + 3 * delta (w.length + 2 + n) k + 3*x by ring,
    mul_add (a * 4^k) (1 + _), add_assoc (2 ^ (1 + cost b + clk w + 2 * (Q-k)))]
  exact hd.add hc

theorem Link.shift_independent {w : Word} {x y n : ℕ} (h : Link w x n y)
    {j t : ℕ} (hj : 2 ^ clk w * j ≡ t [MOD 3 ^ n]) :
    Link w (x+3^w.length*j) n (y+t) := by
  apply (link_y_congr w _ _ (hj.add_left y)).mp
  exact h.translate j

theorem link_choose_shift (S n t : ℕ) :
    ∃ j : ℕ, j < 3 ^ n ∧ 2 ^ S * j ≡ t [MOD 3 ^ n] := by
  obtain ⟨c,hc⟩ := lift_inverse n S
  have h' := hc.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ n))
  refine ⟨c*t % 3 ^ n,Nat.mod_lt _ (by positivity),?_⟩
  apply ((Nat.mod_modEq _ _).mul_left _).trans
  rw [← mul_assoc]
  simpa only [one_mul] using h'.mul_right t

/-- The chosen digit correction is uniform over all hidden words of the fixed length. -/
theorem same_digit_fix (d x z : ℕ) :
    ∃ k : ℕ, k < 3 ^ d ∧ ∀ (b : Letter) (w : Word), w.length + 2 = d →
      Legal (pair b w 0 0) x → Legal (pair b w (3 ^ d) k) z := by
  let Q := 3 ^ d
  have hx : x % Q < Q := Nat.mod_lt _ (by positivity)
  obtain ⟨k,hk,he⟩ := delta_onto (r := d) (t := z + (Q - x%Q))
  have hu : x + delta d k ≡ z [MOD Q] := by
    apply ((Nat.mod_modEq _ _).symm.add he).trans
    rw [show x%Q + (z + (Q - x%Q)) = z + Q by omega]
    exact Nat.add_modEq_right
  refine ⟨k,hk,?_⟩
  intro b w hw h
  subst d
  have h' := ((pair_trigger_iff b w x).mpr h)
  have h'' := Link.correct hk.le hk.le h'
  exact (link_x_congr (pair b w (3^(w.length+2)) k) 0 0 hu).mp h''

/-- A prefix of fixed price S scales every correction rationally, independently of
the prefix letters. This version handles arbitrary tail length n. -/
theorem universal_offset (S d n k : ℕ) (hk : k ≤ 3 ^ d) :
    ∃ j : ℕ, j < 3 ^ (d+n) ∧ ∀ (a : Word) (b : Letter) (w v : Word) (x y z : ℕ),
      clk a = S → w.length + 2 = d → v.length = n →
      Link a x (d+n) y → Link (pair b w (3 ^ d) 0) y n z → Legal v z →
      Legal (a ++ (pair b w (3 ^ d) k ++ v)) (x + 3 ^ a.length*j) := by
  obtain ⟨j,hj,he⟩ := link_choose_shift S (d+n) (delta (d+n) k)
  refine ⟨j,hj,?_⟩
  intro a b w v x y z hs hd hn hx hy hz
  subst S d n
  have ht := hx.shift_independent he
  have hk' := hk.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right _ v.length))
  have hu := hy.correct hk hk'
  have hv := hu.append_iff.mpr hz
  rw [← show (pair b w (3 ^ (w.length+2)) k ++ v).length = w.length+2+v.length by simp] at ht
  apply ht.append_iff.mpr
  simpa only [List.length_append,pair_length] using hv

end Extreme
