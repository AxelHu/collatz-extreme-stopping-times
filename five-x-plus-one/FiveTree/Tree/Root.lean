import FiveTree.Tree.Path
import FiveTree.Inverse.Lift

/-!
# Matching the integer identity to the auxiliary low digits
-/

namespace Five
variable {n k r : ℕ} {z y : ℤ} {e : Fin 4} {w : Word}

def digits (z : ℤ) (e : Fin 4) (l : ℕ) : ℕ :=
  (((2^(1+e.val)*z - 1)/5) % (5:ℤ)^l).toNat

theorem Key.digits_eq (h : Key z e) (l : ℕ) :
    2^(1+e.val)*z ≡ 1 + 5*(digits z e l:ℤ) [ZMOD 5^(l+1)] := by
  have he : 2^(1+e.val)*z = 1+5*((2^(1+e.val)*z-1)/5) := by
    unfold Key Int.ModEq at h
    omega
  have hm := (Int.mod_modEq ((2^(1+e.val)*z-1)/5) ((5:ℤ)^l)).symm
  unfold digits
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),pow_succ']
  conv_lhs => rw [he]
  exact (hm.mul_left' (c:=5)).add_left _

theorem Key.equiv (h : Key z e) (v : Word) :
    Legal v (digits z e v.length) ↔
      (2:ℤ)^(clk v + (1+e.val))*z ≡ (bias v:ℤ) + 5^v.length [ZMOD 5^(v.length+1)] := by
  unfold Legal Link
  rw [Nat.add_zero,mul_zero,add_zero,mul_one,←Int.natCast_modEq_iff]
  push_cast
  rw [pow_add (2:ℤ),mul_assoc]
  exact ⟨fun he => ((h.digits_eq v.length).mul_left _).trans he,
    fun he => ((h.digits_eq v.length).mul_left _).symm.trans he⟩

theorem cancel_dyadic {a b : ℤ} {l m : ℕ}
    (h : 2^m*a ≡ 2^m*b [ZMOD (5:ℤ)^(l+1)]) : a ≡ b [ZMOD 5^(l+1)] := by
  obtain ⟨t,ht⟩ := lift_inverse l m
  have hi := Int.natCast_modEq_iff.mpr ht
  push_cast at hi
  rw [mul_comm] at hi
  have hh := h.mul_left (t:ℤ)
  rw [←mul_assoc,←mul_assoc] at hh
  simpa only [one_mul] using ((hi.mul_right a).symm.trans hh).trans (hi.mul_right b)

theorem Path.legal (h : Path n z y e k w r) (hz : Key z e) :
    Legal w (digits z e w.length) := by
  apply (hz.equiv w).mpr
  have hp : (2:ℤ)^n*z ≡ 2^r*rest k w [ZMOD 5^(w.length+1)] := by
    rw [h.2]
    symm
    exact Int.modEq_modulus_mul_add_iff.mpr (Int.ModEq.refl _)
  rw [h.1,days,pow_add (2:ℤ),mul_assoc] at hp
  have ht := cancel_dyadic hp
  rw [pow_add (2:ℤ),mul_assoc] at ht
  apply cancel_dyadic (m:=4*k)
  refine ht.trans ?_
  rw [rest,mul_add]
  have hk := (period k).symm.mul_right' (c:=(5:ℤ)^w.length)
  rw [one_mul,←pow_succ'] at hk
  exact hk.add_left _

theorem make_path (hz : Key z e) (hw : Legal w (digits z e w.length)) :
    ∃ y : ℤ, Path (clk w+(1+e.val)) z y e 0 w 0 := by
  obtain ⟨y,hy⟩ := ((hz.equiv w).mp hw).symm.dvd
  refine ⟨y,by simp [Path,days,rest]; linarith only [hy]⟩

def decode (n : ℕ) (z : ℤ) (k : ℕ) (w : Word) (r : ℕ) : ℤ :=
  (2^n*z-2^r*rest k w)/5^(w.length+1)

theorem Path.decode_eq (h : Path n z y e k w r) : decode n z k w r = y := by
  rw [decode,h.2,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by positivity)]

end Five
