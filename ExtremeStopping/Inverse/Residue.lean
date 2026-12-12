import ExtremeStopping.Inverse.Lift
import ExtremeStopping.Entropy.Block
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma

/-!
# Ternary concatenation

Translations depend on the entire prefix word. Their linear parts use
only the clock. All identities are finite, including the zero-trit alphabet.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset
open scoped Classical
noncomputable section

/-- Another representation of the alphabet splitting. -/
def join (l : ℕ) {n : ℕ} (x : Block l) (y : Block n) : ℕ := x.val + 3^l*y.val

theorem join_lt {l n : ℕ} (x : Block l) (y : Block n) : join l x y < 3^(l+n) := by
  rw [pow_add]
  unfold join
  have h := Nat.mul_le_mul_left (3^l) y.val_lt
  rw [Nat.mul_succ] at h
  have := x.val_lt
  omega

theorem join_eq {l n : ℕ} (x : Block l) (y : Block n) :
    (join l x y : Block (l+n)).val = join l x y := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (join_lt _ _)]

def joinEquiv (l n : ℕ) : (Block l × Block n) ≃ Block (l+n) where
  toFun p := (join l p.1 p.2 : Block (l+n))
  invFun w := ((w.val:Block l), (w.val/3^l : ℕ))
  left_inv := by
    rintro ⟨x,y⟩
    dsimp only
    rw [join_eq,join,Prod.mk.injEq]
    constructor
    · apply ZMod.val_injective
      rw [ZMod.val_natCast,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.val_lt]
    · rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt x.val_lt,zero_add,
        ZMod.natCast_zmod_val]
  right_inv := by
    intro w
    dsimp only
    rw [join,ZMod.val_natCast,ZMod.val_natCast,← Nat.mod_mul,←pow_add,
      Nat.mod_eq_of_lt w.val_lt,ZMod.natCast_zmod_val]

theorem legal_congr (w : Word) {x z : ℕ} (h : x ≡ z [MOD 3^w.length]) :
    Legal w x ↔ Legal w z := link_x_congr _ _ _ h

theorem legal_unique {w : Word} {x z : ℕ} (h : Legal w x) (h' : Legal w z) :
    x ≡ z [MOD 3^w.length] := Link.unique h h'

theorem legal_out (w : Word) : Legal w (out w 0 0) := out_link _ _ _

theorem Legal.initial {w v : Word} {x : ℕ} (h : Legal (w ++ v) x) :
    Legal w x := by
  have e := (legal_out _).unique h
  rw [out_subordinate,List.length_append,Nat.add_zero] at e
  exact (link_x_congr _ _ _ e).mp (out_link _ _ _) |>.reduce

def scale (n c : ℕ) (y : Block n) : Block n := (2:Block n)^c*y

theorem scale_inj (n c : ℕ) : Function.Injective (scale n c) := by
  intro x y e
  have k : (2^c*x.val : ℕ) ≡ 2^c*y.val [MOD 3^n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using e
  have h : Nat.Coprime (3^n) (2^c) := Nat.Coprime.pow _ _ (by decide)
  have t := Nat.ModEq.cancel_left_of_coprime h k
  exact ZMod.val_injective _ (by simpa [Nat.ModEq,Nat.mod_eq_of_lt x.val_lt,Nat.mod_eq_of_lt y.val_lt] using t)

def offset (n x : ℕ) (w : Word) : Block n :=
  if h : Legal w x then ((h.lift n).choose : Block n) else 0

theorem Legal.offset_link {w : Word} {x : ℕ} (h : Legal w x) (n : ℕ) :
    Link w x n (offset n x w).val := by
  rw [offset,dif_pos h,ZMod.val_natCast]
  exact (link_y_congr _ _ _ (Nat.mod_modEq _ _)).mpr (h.lift n).choose_spec.2

def residual {n : ℕ} (x : ℕ) (w : Word) (y : Block n) : Block n :=
  offset n x w + scale n (clk w) y

theorem Legal.residual_link {w : Word} {x n : ℕ} (h : Legal w x) (y : Block n) :
    Link w (x+3^w.length*y.val) n (residual x w y).val := by
  have ht := (h.offset_link n).translate y.val
  have e : (residual x w y).val ≡ (offset n x w).val + 2^clk w*y.val [MOD 3^n] := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_add,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rfl
  exact (link_y_congr _ _ _ e).mpr ht

theorem legal_append {w v : Word} {x n : ℕ} (hv : v.length = n) (y : Block n) :
    Legal (w ++ v) (x + 3^w.length*y.val) ↔ Legal w x ∧ Legal v (residual x w y).val := by
  subst n
  by_cases h : Legal w x
  · exact (h.residual_link y).append_iff.trans (and_iff_right h).symm
  · have hc : x+3^w.length*y.val ≡ x [MOD 3^w.length] := by simp [Nat.ModEq]
    exact iff_of_false (fun hx => h ((legal_congr w hc).mp hx.initial)) (fun hw => h hw.1)

theorem offset_inj {A : Finset Word} {n x l s : ℕ}
    (hl : ∀ w ∈ A, w.length = l ∧ clk w = s ∧ Legal w x) (hb : 2^s ≤ 3^n) :
    Set.InjOn (offset n x) A := by
  intro w hw v hv h
  obtain ⟨hw₁,hw₂,hx⟩ := hl w hw
  obtain ⟨hv₁,hv₂,hv'⟩ := hl v hv
  have e := hx.offset_link n
  rw [h] at e
  exact Link.separated (hw₁.trans hv₁.symm) (hw₂.trans hv₂.symm) (hv₂.symm ▸ hb)
    e (hv'.offset_link n)

def residualEquiv {n : ℕ} (x : ℕ) (w : Word) : Equiv.Perm (Block n) :=
  Equiv.ofBijective (residual x w) (Finite.injective_iff_bijective.mp
    (fun _ _ h => scale_inj n (clk w) (add_left_cancel h)))

end
end Extreme
