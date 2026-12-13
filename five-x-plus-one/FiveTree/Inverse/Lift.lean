import FiveTree.Inverse.Code
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Fintype.Card

namespace Five

private theorem copr (d s : ℕ) : Nat.Coprime (5 ^ d) (2 ^ s) :=
  Nat.Coprime.pow _ _ (by decide)

theorem lift_sixteen {r k : ℕ} :
    16 ^ k ≡ 1 [MOD 5 ^ (r+1)] ↔ 5 ^ r ∣ k := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_cases hk : k = 0
  · simp [hk,Nat.ModEq]
  have h : 1 < 16 ^ k := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 16) (Nat.pos_of_ne_zero hk)
  have hp : padicValNat 5 (16 ^ k - 1) = 1 + padicValNat 5 k := by
    have h' := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5)
      (by decide : 1 < 16) (by decide) (by decide) hk
    have v : padicValNat 5 (16-1) = 1 := by
      have hu := (padicValNat_dvd_iff_le (by decide : (16-1:ℕ) ≠ 0) (p:=5) (n:=1)).mp (by decide)
      have hv : ¬ 2 ≤ padicValNat 5 (16-1) := by
        rw [← padicValNat_dvd_iff_le (by decide)]
        decide
      omega
    simpa only [one_pow, v] using h'
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h.le,
    padicValNat_dvd_iff_le (by omega), padicValNat_dvd_iff_le hk, hp]
  omega

theorem lift_distinct {r a b : ℕ} :
    16 ^ a ≡ 16 ^ b [MOD 5 ^ (r+1)] ↔ a ≡ b [MOD 5 ^ r] := by
  have aux : ∀ i j : ℕ, i ≤ j →
      (16 ^ i ≡ 16 ^ j [MOD 5 ^ (r+1)] ↔ i ≡ j [MOD 5 ^ r]) := by
    intro i j hij
    rw [Nat.modEq_iff_dvd' hij, ← lift_sixteen]
    have hc : Nat.Coprime (5 ^ (r+1)) (16 ^ i) := Nat.Coprime.pow _ _ (by decide)
    rw [← Nat.add_sub_of_le hij, pow_add 16 i, Nat.add_sub_cancel_left]
    constructor
    · intro h
      apply Nat.ModEq.cancel_left_of_coprime hc
      simpa only [mul_one] using h.symm
    · intro h
      simpa using h.symm.mul_left (16 ^ i)
  rcases Nat.le_total a b with h|h
  · exact aux a b h
  · rw [Nat.ModEq.comm, Nat.ModEq.comm (a := a) (b := b)]
    exact aux b a h

theorem lift_order (r : ℕ) :
    2 ^ (4 * 5 ^ r) ≡ 1 [MOD 5 ^ (r+1)] := by
  rw [pow_mul]
  exact lift_sixteen.mpr (dvd_refl _)

theorem lift_inverse (r s : ℕ) :
    ∃ t : ℕ, 2 ^ s * t ≡ 1 [MOD 5 ^ (r+1)] := by
  have h : s ≤ 4 * 5 ^ r * s := by
    have h' : 1 ≤ 5 ^ r := Nat.one_le_pow _ _ (by decide)
    nlinarith
  refine ⟨2 ^ (4 * 5 ^ r * s - s), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le h, pow_mul]
  simpa using (lift_order r).pow s

theorem lift_residue {r y : ℕ} (hy : y ≡ 1 [MOD 5]) :
    ∃ k : ℕ, k < 5 ^ r ∧ 16 ^ k ≡ y [MOD 5 ^ (r+1)] := by
  let u : Fin (5 ^ r) → Fin (5 ^ r) := fun k =>
    ⟨(16 ^ k.val / 5) % 5 ^ r, Nat.mod_lt _ (by positivity)⟩
  have dv : ∀ k : ℕ, 16 ^ k = 1 + 5 * (16 ^ k / 5) := by
    intro k
    have hw : 16 ^ k ≡ 1 [MOD 5] := by simpa using (by decide : 16 ≡ 1 [MOD 5]).pow k
    have ht := Nat.mod_add_div (16 ^ k) 5
    unfold Nat.ModEq at hw
    omega
  have inj : Function.Injective u := by
    intro i j h
    have hc : 16 ^ i.val / 5 ≡ 16 ^ j.val / 5 [MOD 5 ^ r] := congrArg Fin.val h
    have hk : i.val ≡ j.val [MOD 5 ^ r] := by
      apply lift_distinct.mp
      rw [dv i.val, dv j.val, pow_succ']
      exact (hc.mul_left' 5).add_left 1
    unfold Nat.ModEq at hk
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hk)
  obtain ⟨k,hk⟩ := (Finite.surjective_of_injective inj)
    ⟨(y / 5) % 5 ^ r, Nat.mod_lt _ (by positivity)⟩
  have hc : 16 ^ k.val / 5 ≡ y / 5 [MOD 5 ^ r] := congrArg Fin.val hk
  have he : y = 1 + 5 * (y / 5) := by
    have := Nat.mod_add_div y 5
    unfold Nat.ModEq at hy
    omega
  refine ⟨k.val,k.isLt,?_⟩
  rw [dv k.val, he, pow_succ']
  exact (hc.mul_left' 5).add_left 1

theorem bias_mod (w : Word) : bias w + 5 ^ w.length ≡ 2 ^ clk w [MOD 5] := by
  induction w with
  | nil => decide
  | cons a w _ =>
    have hk : 2 ^ (4 * a.k) ≡ 1 [MOD 5] := by
      rw [pow_mul]
      simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow a.k
    rw [bias_cons, clk_cons, cost, add_assoc (4 * a.k), pow_add 2 (4 * a.k),
      List.length_cons, pow_succ', add_assoc, ← mul_add]
    have h := hk.mul_right (2 ^ (tailCost a + clk w))
    rw [one_mul, add_comm (tailCost a)] at h
    rw [add_comm (tailCost a)]
    exact Nat.add_modulus_mul_modEq_iff.mpr h.symm

def Link (w : Word) (x n y : ℕ) : Prop :=
  2 ^ clk w * (1 + 5*x) ≡ bias w + 5 ^ w.length * (1 + 5*y) [MOD 5 ^ (w.length+n+1)]

def Legal (w : Word) (x : ℕ) : Prop := Link w x 0 0

theorem link_output (w : Word) (n y : ℕ) :
    ∃ x : ℕ, x < 5 ^ (w.length+n) ∧ Link w x n y := by
  obtain ⟨c,hc⟩ := lift_inverse (w.length+n) (clk w)
  let Z := bias w + 5 ^ w.length * (1 + 5*y)
  have ht : Z ≡ 2 ^ clk w [MOD 5] := by
    have hv : 1 + 5*y ≡ 1 [MOD 5] := by simp [Nat.ModEq]
    exact ((hv.mul_left _).add_left _).trans (by simpa only [mul_one] using bias_mod w)
  have he := (ht.mul_right c).trans
    (hc.of_dvd (dvd_pow_self 5 (by omega)))
  have h3 : Z*c = 1 + 5 * (Z*c / 5) := by
    have := Nat.mod_add_div (Z*c) 5
    unfold Nat.ModEq at he
    omega
  let x := (Z*c / 5) % 5 ^ (w.length+n)
  have hx : 1 + 5*x ≡ Z*c [MOD 5 ^ (w.length+n+1)] := by
    conv_rhs => rw [h3]
    rw [pow_succ']
    exact ((Nat.mod_modEq _ _).mul_left' 5).add_left 1
  refine ⟨x, Nat.mod_lt _ (by positivity), ?_⟩
  unfold Link
  apply (hx.mul_left _).trans
  rw [mul_left_comm]
  simpa only [mul_one] using hc.mul_left Z

theorem Link.unique {w : Word} {x x' n y : ℕ} (h : Link w x n y) (h' : Link w x' n y) :
    x ≡ x' [MOD 5 ^ (w.length+n)] := by
  have hr := Nat.ModEq.cancel_left_of_coprime (copr _ _) (h.trans h'.symm)
  have hs := Nat.ModEq.add_left_cancel' 1 hr
  rw [pow_succ'] at hs
  exact Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hs

theorem Link.input_unique {w : Word} {x n y y' : ℕ} (h : Link w x n y) (h' : Link w x n y') :
    y ≡ y' [MOD 5 ^ n] := by
  have hr := Nat.ModEq.add_left_cancel' (bias w) (h.symm.trans h')
  rw [add_assoc, pow_add] at hr
  have hs := Nat.ModEq.mul_left_cancel' (by positivity : 5 ^ w.length ≠ 0) hr
  have ht := Nat.ModEq.add_left_cancel' 1 hs
  rw [pow_succ'] at ht
  exact Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) ht

theorem Link.reduce {w : Word} {x n y : ℕ} (h : Link w x n y) : Legal w x := by
  have hr := Nat.ModEq.of_dvd
    (Nat.pow_dvd_pow 5 (by omega : w.length+1 ≤ w.length+n+1)) h
  unfold Legal Link
  simp only [Nat.add_zero, mul_zero, mul_one, mul_add, ← mul_assoc, ← pow_succ] at hr ⊢
  rw [← add_assoc, Nat.modEq_add_modulus_mul_iff] at hr
  exact hr

theorem link_x_congr (w : Word) (n y : ℕ) {x x' : ℕ} (he : x ≡ x' [MOD 5 ^ (w.length+n)]) :
    Link w x n y ↔ Link w x' n y := by
  have h := ((he.mul_left' 5).add_left 1).mul_left (2 ^ clk w)
  rw [← pow_succ'] at h
  exact ⟨fun q => h.symm.trans q, fun q => h.trans q⟩

theorem link_y_congr (w : Word) (x n : ℕ) {y y' : ℕ} (he : y ≡ y' [MOD 5 ^ n]) :
    Link w x n y ↔ Link w x n y' := by
  have h := (((he.mul_left' 5).add_left 1).mul_left' (5^w.length)).add_left (bias w)
  rw [← pow_succ', ← pow_add, ← add_assoc] at h
  exact ⟨fun q => q.trans h, fun q => q.trans h.symm⟩

theorem Legal.lift {w : Word} {x : ℕ} (h : Legal w x) (n : ℕ) :
    ∃ y : ℕ, y < 5 ^ n ∧ Link w x n y := by
  let a := 2 ^ clk w * (1 + 5 * x)
  let b := bias w + 5 ^ w.length
  let m := 5 ^ (w.length+n+1)
  have he : a ≡ b [MOD 5 ^ (w.length+1)] := by
    simpa only [Legal, Link, Nat.add_zero, mul_zero, mul_one] using h
  have hm : 5 ^ (w.length+1) ∣ m := Nat.pow_dvd_pow _ (by omega)
  have hp : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hg : a + m*b ≡ a [MOD m] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have hb : b ≤ a+m*b := by nlinarith
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_exists_eq_add hb).mp
    (((hg.of_dvd hm).trans he).symm)
  have hw : Link w x n y := by
    change a ≡ _ [MOD m]
    apply hg.symm.trans
    rw [hy]
    unfold b
    rw [mul_add, mul_one, ← add_assoc, ← mul_assoc, ← pow_succ]
  exact ⟨y % 5 ^ n,Nat.mod_lt _ (by positivity),(link_y_congr _ _ _ (Nat.mod_modEq _ _)).mpr hw⟩

theorem Link.translate {w : Word} {x n y : ℕ} (h : Link w x n y) (t : ℕ) :
    Link w (x+5^w.length*t) n (y+2^clk w*t) := by
  have hh := Nat.ModEq.add_right (2 ^ clk w * 5 * 5 ^ w.length * t) h
  unfold Link
  convert hh using 1 <;> ring

theorem Link.append_iff {w v : Word} {x y : ℕ} (h : Link w x v.length y) :
    Legal (w ++ v) x ↔ Legal v y := by
  unfold Legal Link
  simp only [clk_append, bias_append, List.length_append, Nat.add_zero, mul_zero, mul_one]
  have hh := Nat.ModEq.mul_left (2 ^ clk v) h
  rw [pow_add 2, pow_add 5 w.length v.length,
    mul_comm (2 ^ clk w), mul_assoc (2 ^ clk v) (2 ^ clk w)]
  rw [mul_add (2 ^ clk v) (bias w), mul_left_comm (2 ^ clk v) (5 ^ w.length)] at hh
  rw [add_assoc (2 ^ clk v * bias w), ← mul_add]
  constructor
  · intro h'
    have h'' := Nat.ModEq.add_left_cancel' _ (hh.symm.trans h')
    rw [add_assoc w.length, pow_add 5 w.length] at h''
    exact Nat.ModEq.mul_left_cancel' (by positivity : 5 ^ w.length ≠ 0) h''
  · intro h'
    apply hh.trans
    rw [add_assoc w.length, pow_add 5 w.length]
    exact (h'.mul_left' _).add_left _

theorem Link.separated {w v : Word} {x n y : ℕ}
    (hlen : w.length = v.length) (hc : clk w = clk v)
    (hb : 2 ^ clk v ≤ 5 ^ n) (h : Link w x n y) (h' : Link v x n y) :
    w = v := by
  unfold Link at h h'
  rw [hlen,hc] at h
  have hq := Nat.ModEq.add_right_cancel' _ (h.symm.trans h')
  exact Five.separated hlen rfl hc rfl hb
    (hq.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ _)))

noncomputable def out (w : Word) (n y : ℕ) : ℕ := (link_output w n y).choose

theorem out_bound (w : Word) (n y : ℕ) : out w n y < 5 ^ (w.length+n) :=
  (link_output w n y).choose_spec.1

theorem out_link (w : Word) (n y : ℕ) : Link w (out w n y) n y :=
  (link_output w n y).choose_spec.2

theorem out_eq_mod (w : Word) (n y x : ℕ) : out w n y ≡ x [MOD 5 ^ (w.length+n)] ↔
    Link w x n y :=
  ⟨fun h => (link_x_congr _ _ _ h).mp (out_link _ _ _),
   fun h => (out_link _ _ _).unique h⟩

theorem out_subordinate (w v : Word) :
    out (w ++ v) 0 0 = out w v.length (out v 0 0) := by
  have h := (out_link w v.length (out v 0 0)).append_iff.mpr (out_link v 0 0)
  have ht := (out_link (w ++ v) 0 0).unique h
  have hu := out_bound (w ++ v) 0 0
  have hv := out_bound w v.length (out v 0 0)
  unfold Nat.ModEq at ht
  rw [Nat.mod_eq_of_lt hu,List.length_append,Nat.add_zero,Nat.mod_eq_of_lt hv] at ht
  exact ht

end Five
