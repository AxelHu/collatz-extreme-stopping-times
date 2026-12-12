import ExtremeStopping.Inverse.Pack
import ExtremeStopping.Transport.Price

/-!
# Products of fixed-width fixed-entropy lots

The clock may vary between lots, but not within a lot. Tables are
arbitrary streams; no probability law on them is used.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

structure Batch (d M L : ℕ) where
  A : Lot
  S : ℕ
  size : A.card = M
  cap : S ≤ L
  ok : ∀ w ∈ A, w.length = d ∧ clk w = S

abbrev Book (d M L : ℕ) := ℕ → Batch d M L

namespace Book
variable {d M L : ℕ} (t : Book d M L)

def lot : ℕ → Lot
  | 0 => {[]}
  | b+1 => pack (lot b) (t b).A

def time : ℕ → ℕ
  | 0 => 0
  | b+1 => time b + (t b).S

def tail (b : ℕ) : Book d M L := fun j => t (b+j)

@[simp] theorem lot_zero : lot t 0 = {[]} := rfl
@[simp] theorem time_zero : time t 0 = 0 := rfl

theorem lot_add (b m : ℕ) : lot t (b+m) = pack (lot t b) (lot (tail t b) m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, lot,ih,lot,pack_assoc]
    rfl

theorem time_add (b m : ℕ) : time t (b+m) = time t b + time (tail t b) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,time,ih,time,add_assoc]
    rfl

theorem time_max (b : ℕ) : time t b ≤ L*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [time,Nat.mul_succ]
    exact Nat.add_le_add ih (t b).cap

theorem homogeneous (b : ℕ) : ∀ w ∈ lot t b, w.length = d*b ∧ clk w = time t b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [lot,time]
    intro z hz
    obtain ⟨w,hw,v,hv,rfl⟩ := mem_pack.mp hz
    obtain ⟨hl,hs⟩ := ih w hw
    obtain ⟨hl',hs'⟩ := (t b).ok v hv
    simp only [clk_append,List.length_append,hl,hs,hl',hs',Nat.mul_succ,and_self]

theorem lengths (b : ℕ) : ∀ w ∈ lot t b, w.length = d*b :=
  fun w hw => (homogeneous t b w hw).1

theorem size (b : ℕ) : (lot t b).card = M^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [lot,pack_card (lengths t b),ih,(t b).size,pow_succ]

/-- Appending a lot changes neither the prefix nor its price. -/
def put (b : ℕ) (u : Batch d M L) : Book d M L :=
  Function.update t b u

theorem put_pre {b j : ℕ} (u : Batch d M L) (h : j ≤ b) :
    lot (put t b u) j = lot t j ∧ time (put t b u) j = time t j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨he,hf⟩ := ih (by omega)
    have hx : put t b u j = t j := Function.update_of_ne (by omega) _ _
    rw [lot,lot,time,time,hx,he,hf]
    exact ⟨rfl,rfl⟩

theorem put_next (b : ℕ) (u : Batch d M L) :
    lot (put t b u) (b+1) = pack (lot t b) u.A ∧
      time (put t b u) (b+1) = time t b + u.S := by
  obtain ⟨he,hf⟩ := put_pre t u (le_refl b)
  have hx : put t b u b = u := Function.update_self _ _ _
  rw [lot,time,hx,he,hf]
  exact ⟨rfl,rfl⟩

def legalLot (b x : ℕ) := meet (lot t b) x

def count (b x : ℕ) : ℝ := (legalLot t b x).card

theorem count_nn (b x : ℕ) : 0 ≤ count t b x := Nat.cast_nonneg _

theorem count_congr {b x z : ℕ} (he : x ≡ z [MOD 3^(d*b)]) :
    count t b x = count t b z := by
  rw [count,count,legalLot,legalLot,meet_congr (lengths t b) he]

theorem count_add (b m x : ℕ) (y : Block (d*m)) :
    count t (b+m) (x + 3^(d*b)*y.val) =
      ∑ w ∈ legalLot t b x, count (tail t b) m (residual x w y).val := by
  rw [count,legalLot,lot_add,card_meet_pack (lengths t b) (lengths (tail t b) m),
    Nat.cast_sum]
  rfl

theorem mass (b : ℕ) :
    ∑ x : Block (d*b), count t b x.val = (M:ℝ)^b := by
  simp only [count,legalLot,←Nat.cast_sum,sum_meet_card (lengths t b),size,Nat.cast_pow]

theorem count_step_bound (b z : ℕ) :
    count t (b+1) z ≤ count t b z * M := by
  let x := z % 3^(d*b)
  let y : Block (d*1) := (z / 3^(d*b) : ℕ)
  have hx : x ≡ z [MOD 3^(d*b)] := Nat.mod_modEq _ _
  have hy : x + 3^(d*b)*y.val ≡ z [MOD 3^(d*(b+1))] := by
    dsimp only [x,y]
    rw [ZMod.val_natCast,← Nat.mod_mul,←pow_add,←mul_add]
    exact Nat.mod_modEq _ _
  rw [←count_congr t hy,count_add,←count_congr t hx]
  have h (w : Word) : count (tail t b) 1 (residual x w y).val ≤ M := by
    let a := lot (tail t b) 1
    have hcard : a.card = M := by simp [a,size]
    unfold count legalLot
    exact_mod_cast (card_filter_le a _).trans hcard.le
  calc
    _ ≤ ∑ _w ∈ legalLot t b x, (M:ℝ) := sum_le_sum fun w _ => h w
    _ = _ := by rw [sum_const,nsmul_eq_mul,count]

def factor (d M : ℕ) : ℝ := (M:ℝ)/3^d

def density (b x : ℕ) : ℝ := count t b x / factor d M ^ b

theorem density_nn (b x : ℕ) : 0 ≤ density t b x := by
  have h := count_nn t b x
  unfold density factor
  positivity

@[simp] theorem density_zero (x : ℕ) : density t 0 x = 1 := by
  have hp : Legal [] x := by simp [Legal,Link,Nat.ModEq]
  have e : legalLot t 0 x = {[]} := by
    ext w
    rw [legalLot,mem_meet,lot_zero]
    exact and_iff_left_of_imp (fun h => (mem_singleton.mp h).symm ▸ hp)
  simp [density,count,e]

theorem factor_pos (d : ℕ) {M : ℕ} (hM : 0 < M) : 0 < factor d M := by
  unfold factor
  positivity

theorem density_mass (hM : 0 < M) (b : ℕ) :
    ∑ x : Block (d*b), density t b x.val = Fintype.card (Block (d*b)) := by
  simp only [density,div_eq_mul_inv,←sum_mul,mass,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  rw [factor,div_pow,pow_mul]
  field_simp

theorem density_congr {b x z : ℕ} (he : x ≡ z [MOD 3^(d*b)]) :
    density t b x = density t b z := by rw [density,density,count_congr t he]

theorem density_add (hM : 0 < M) (b m x : ℕ) (y : Block (d*m)) :
    density t (b+m) (x + 3^(d*b)*y.val) * factor d M ^ b =
      ∑ w ∈ legalLot t b x, density (tail t b) m (residual x w y).val := by
  rw [density,count_add,pow_add]
  simp only [density,div_eq_mul_inv,←sum_mul]
  have h := factor_pos d hM
  field_simp

end Book
end
end Extreme
