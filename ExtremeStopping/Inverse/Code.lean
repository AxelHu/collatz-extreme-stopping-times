import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Induction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A finite ternary code for inverse Collatz gaps

All clocks and numerators are nonnegative integers. For a word w with r letters
and clock S, denoting its affine inverse code by f_w, we use

  2^S (1 + 3 f_w(x)) = bias w + 3^r (1 + 3x).

Thus no dyadic denominators need to be carried. Equivalently
bias w = 2^S + 3 C_w - 3^r in the notation of the paper.
-/

namespace Extreme

structure Letter where
  k : ℕ
  e : Bool
  deriving DecidableEq, Repr

abbrev Word := List Letter

def tailCost (a : Letter) : ℕ := 1 + a.e.toNat
def cost (a : Letter) : ℕ := 2 * a.k + tailCost a

def clk : Word → ℕ
  | [] => 0
  | a :: w => cost a + clk w

def bias : Word → ℕ
  | [] => 0
  | a :: w => 2 ^ (clk w + tailCost a) + 3 * bias w

@[simp] theorem clk_nil : clk [] = 0 := rfl
@[simp] theorem bias_nil : bias [] = 0 := rfl
@[simp] theorem clk_cons (a : Letter) (w : Word) : clk (a :: w) = cost a + clk w := rfl
theorem bias_cons (a : Letter) (w : Word) :
    bias (a :: w) = 2 ^ (clk w + tailCost a) + 3 * bias w := rfl

theorem tail_bounds (a : Letter) : 1 ≤ tailCost a ∧ tailCost a ≤ 2 := by
  rcases a with ⟨k, _|_⟩ <;> simp [tailCost]

theorem cost_pos (a : Letter) : 1 ≤ cost a := by
  have h := tail_bounds a
  unfold cost
  omega

@[simp] theorem clk_append (w v : Word) :
    clk (w ++ v) = clk w + clk v := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, add_assoc]

theorem bias_append (w v : Word) :
    bias (w ++ v) = 2 ^ clk v * bias w + 3 ^ w.length * bias v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, bias_cons, clk_append, List.length_cons, ih, pow_add]
    ring

theorem bias_lt (w : Word) : bias w < 2 ^ clk w * 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold cost; omega : clk w + tailCost a ≤ cost a + clk w)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by have := cost_pos a; omega : clk w + 1 ≤ cost a + clk w)
    rw [pow_succ] at h2
    have h3 : 1 ≤ 3 ^ w.length := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_left (2 ^ (cost a + clk w)) h3
    have h5 := Nat.mul_le_mul_right (3 ^ w.length) h2
    rw [bias_cons, clk_cons, List.length_cons, pow_succ]
    nlinarith only [h, h4, h5, ih]

theorem bias_even (w : Word) : 2 ∣ bias w := by
  induction w with
  | nil => exact dvd_zero _
  | cons a w ih =>
    rw [bias_cons]
    exact Nat.dvd_add (dvd_pow_self _ (by have := tail_bounds a; omega)) (dvd_mul_of_dvd_right ih _)

theorem bias_last (w : Word) (a : Letter) :
    bias (w ++ [a]) = 2 ^ tailCost a * (2 ^ (2 * a.k) * bias w + 3 ^ w.length) := by
  rw [bias_append]
  simp only [bias_cons, bias_nil, clk_cons, clk_nil, Nat.add_zero, zero_add, mul_zero, cost, pow_add]
  ring

theorem bias_inner_odd (w : Word) (a : Letter) :
    (2 ^ (2 * a.k) * bias w + 3 ^ w.length) % 2 = 1 := by
  have h := dvd_mul_of_dvd_right (bias_even w) (2 ^ (2 * a.k))
  have ho : 3 ^ w.length ≡ 1 [MOD 2] := by
    simpa using (show 3 ≡ 1 [MOD 2] by decide).pow w.length
  have hu := Nat.mod_eq_zero_of_dvd h
  unfold Nat.ModEq at ho
  omega

theorem bias_not_eight (w : Word) (hn : w ≠ []) : ¬ 8 ∣ bias w := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a _ =>
    have h := bias_inner_odd w a
    have ht := tail_bounds a
    rw [bias_last]
    rcases (by omega : tailCost a = 1 ∨ tailCost a = 2) with h'|h' <;>
      rw [h'] <;> norm_num <;> omega

theorem last_bit_eq {w v : Word} {a b : Letter}
    (h : bias (w ++ [a]) = bias (v ++ [b])) : a.e = b.e := by
  have hw := bias_inner_odd w a
  have hv := bias_inner_odd v b
  rw [bias_last, bias_last] at h
  cases ha : a.e <;> cases hb : b.e <;> simp [tailCost, ha, hb] at h ⊢ <;> omega

theorem clock_eq_last_of_nonempty {w v : Word} {a b : Letter}
    (hw : w ≠ []) (hv : v ≠ []) (hlen : w.length = v.length)
    (h : bias (w ++ [a]) = bias (v ++ [b])) : a.k = b.k := by
  have he := last_bit_eq h
  rw [bias_last, bias_last, show tailCost a = tailCost b from by simp [tailCost, he],
    hlen] at h
  have hc := Nat.add_right_cancel (Nat.mul_left_cancel (by positivity : 0 < 2 ^ tailCost b) h)
  have aux : ∀ (x y : Word) (i j : ℕ), x ≠ [] →
      2 ^ (2 * i) * bias x = 2 ^ (2 * j) * bias y → ¬ i < j := by
    intro x y i j hx hh hij
    have ht : 2 ^ (2 * i + 2) ∣ 2 ^ (2 * j) := Nat.pow_dvd_pow _ (by omega)
    have hdiv := Nat.mul_dvd_mul ht (bias_even y)
    rw [← hh, pow_add, mul_assoc] at hdiv
    exact bias_not_eight x hx (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ (2 * i)) hdiv)
  exact Nat.le_antisymm (Nat.le_of_not_gt (aux v w b.k a.k hv hc.symm))
    (Nat.le_of_not_gt (aux w v a.k b.k hw hc))

theorem bias_injective {w v : Word} (hlen : w.length = v.length)
    (hc : clk w = clk v) (h : bias w = bias v) : w = v := by
  induction w using List.reverseRecOn generalizing v with
  | nil => simpa using hlen.symm
  | append_singleton w a ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton v b _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have he := last_bit_eq h
      have hk : a.k = b.k := by
        by_cases hw : w = []
        · have hv : v = [] := by simpa [hw] using hlen.symm
          simp [hw, hv, cost, tailCost, he] at hc
          omega
        · exact clock_eq_last_of_nonempty hw (by intro hv; apply hw; simpa [hv] using hlen) hlen h
      have ha : a = b := by cases a; cases b; simp_all
      subst b
      have hc' : clk w = clk v := by simpa using hc
      rw [bias_append, bias_append, hlen] at h
      have h' := Nat.mul_left_cancel (by positivity : 0 < 2 ^ clk [a]) (Nat.add_right_cancel h)
      exact congrArg (fun l => l ++ [a]) (ih hlen hc' h')

theorem separated {w v : Word} {r S n : ℕ} (hlw : w.length = r) (hlv : v.length = r)
    (hcw : clk w = S) (hcv : clk v = S) (hb : 2 ^ S ≤ 3 ^ n)
    (he : bias w ≡ bias v [MOD 3 ^ (r+n)]) : w = v := by
  have hw := bias_lt w
  have hv := bias_lt v
  rw [hlw, hcw] at hw
  rw [hlv, hcv] at hv
  have bound : 2 ^ S * 3 ^ r ≤ 3 ^ (r+n) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hb
  apply bias_injective (hlw.trans hlv.symm) (hcw.trans hcv.symm)
  unfold Nat.ModEq at he
  simpa only [Nat.mod_eq_of_lt (hw.trans_le bound),
      Nat.mod_eq_of_lt (hv.trans_le bound)] using he

end Extreme
