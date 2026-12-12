import ExtremeStopping.Tables.Density

/-!
# A density deficit on every offset

At an unaligned starting position reveal j < d extra trits. This can
multiply a uniform average by at most 3^j, a fixed loss independent of D.
-/

namespace Extreme.Book
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section
variable {d M L : ℕ} (t : Book d M L)

def alignedGain (b m x : ℕ) (y : Block (d*m)) : ℝ :=
  max 0 (topLog (density t (b+m) (x+3^(d*b)*y.val)) - topLog (density t b x))

theorem gain_mass (hM : 0 < M) (b m x : ℕ) :
    (∑ y, alignedGain t b m x y) ≤ Fintype.card (Block (d*m)) := by
  calc
    _ ≤ ∑ y : Block (d*m), density t (b+m) (x+3^(d*b)*y.val) / max 1 (density t b x) :=
      sum_le_sum (fun y _ => topLog_mean (density_nn t _ _))
    _ ≤ _ := by
      simp only [div_eq_mul_inv,←sum_mul,density_sum t hM]
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem gain_upper (hM : 0 < M) (b m x : ℕ) (y : Block (d*m)) {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ z, topLog (density (tail t b) m z) ≤ A) :
    alignedGain t b m x y ≤ A :=
  topLog_gain ha (density_cap t hM b m x y (fun z => topLog_to_exp (h z)))

theorem gain_formula (hd : 0 < d) (hM : 0 < M) (b j m x : ℕ) (hj : j < d)
    (y : Block (d*m)) :
    (price d M L hd hM).gain (d*m) t (d*b+j) x y =
      alignedGain t b m (x%3^(d*b))
        (↑(join j ((x/3^(d*b):ℕ) : Block j) y)) := by
  have ht : (d*b+j)/d = b := by
    rw [Nat.mul_add_div hd,Nat.div_eq_of_lt hj,add_zero]
  have ht' : (d*b+j+d*m)/d = b+m := by rw [Nat.add_mul_div_left _ _ hd,ht]
  rw [Price.gain]
  change max 0 (topLog (density t ((d*b+j+d*m)/d) _) - topLog (density t ((d*b+j)/d) x)) = _
  rw [ht,ht',density_congr t (b:=b) (Nat.mod_modEq x (3^(d*b))).symm]
  have hc := truncated_input (l:=d*b) (j:=j) x y
  rw [←mul_add] at hc
  rw [density_congr t hc]
  rfl

theorem density_saving (hd : 0 < d) (hM : 0 < M) {a : ℝ} (ha : 0 < a)
    (env : (price d M L hd hM).Envelope a) : (price d M L hd hM).Saving a := by
  refine ⟨a/2,by positivity,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := env.1 e he
  obtain ⟨p,hp⟩ := exists_nat_gt ((3:ℝ)^d/(a/2))
  let m := p+N+1
  have hmp : p < m := by dsimp [m]; omega
  have hmn : N < m := by dsimp [m]; omega
  have hm : m ≤ d*m := Nat.le_mul_of_pos_left _ hd
  have hbig : (3:ℝ)^d ≤ (a-a/2)*(d*m : ℕ) := by
    rw [show a-a/2 = a/2 by ring,mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < a/2)).mp
    exact hp.le.trans (by exact_mod_cast hmp.le.trans hm)
  refine ⟨d*m,by omega,?_⟩
  intro t i x
  let j := i%d
  let b := i/d
  have heq : i = d*b+j := (Nat.div_add_mod _ _).symm
  have hj : j < d := Nat.mod_lt _ hd
  rw [heq]
  simp_rw [gain_formula t hd hM b j m x hj]
  constructor
  · intro y
    refine gain_upper _ hM _ _ _ _ (by positivity) (fun z => ?_)
    rw [← aligned_score _ hd hM]
    exact hN _ (hmn.le.trans hm) (dvd_mul_right d m) _ _
  · have hs := fixed_low_sum j (d*m) (alignedGain t b m (x%3^(d*b)))
      (fun _ => le_max_left _ _) ((x/3^(d*b):ℕ) : Block j)
    refine hs.trans ?_
    have h3 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hj.le
    rw [mul_comm (Fintype.card (Block (d*m)) : ℝ)]
    exact mul_le_mul (h3.trans hbig) (gain_mass _ hM _ _ _)
      (sum_nonneg fun _ _ => le_max_left _ _) ((by positivity : (0:ℝ) ≤ 3^d).trans hbig)

end
end Extreme.Book
