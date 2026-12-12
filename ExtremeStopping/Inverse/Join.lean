import ExtremeStopping.Inverse.Residue

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

theorem sum_split (l n : ℕ) (f : ℕ → ℝ) :
    (∑ w : Block (l+n), f w.val) = ∑ x : Block l, ∑ y : Block n, f (join l x y) := by
  rw [← Equiv.sum_comp (joinEquiv l n) (fun w => f w.val),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change f (join l x y : Block (l+n)).val = f _
  rw [join_eq]

theorem fixed_low_sum (j n : ℕ) (f : Block n → ℝ) (hf : ∀ z, 0 ≤ f z) (x : Block j) :
    (∑ y : Block n, f ↑(join j x y)) ≤ (3:ℝ)^j * ∑ z : Block n, f z := by
  have h := sum_split j n (fun w => f ↑w)
  calc
    _ ≤ ∑ u : Block j, ∑ y : Block n, f ↑(join j u y) := by
      exact single_le_sum (f := fun u : Block j => ∑ y : Block n, f ↑(join j u y))
        (fun u _ => sum_nonneg (fun y _ => hf _)) (mem_univ x)
    _ = ∑ w : Block (j+n), f w.val := h.symm
    _ = _ := by
      rw [Nat.add_comm j n,sum_split n j (fun w => f ↑w),mul_sum]
      apply sum_congr rfl
      intro z _
      have aux (a : Block j) : (join n z a : Block n) = z := by
        apply ZMod.val_injective
        rw [join,ZMod.val_natCast,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.val_lt]
      simp only [aux,sum_const,card_univ,nsmul_eq_mul,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]

theorem truncated_input {l j D : ℕ} (x : ℕ) (z : Block D) :
    x%3^(l+j)+3^(l+j)*z.val ≡
    x%3^l + 3^l*((join j ((x/3^l : ℕ) : Block j) z : Block D).val) [MOD 3^(l+D)] := by
  have e : x%3^(l+j)+3^(l+j)*z.val =
      x%3^l + 3^l*join j ((x/3^l : ℕ) : Block j) z := by
    rw [pow_add,Nat.mod_mul,join,ZMod.val_natCast]
    ring
  rw [e,pow_add,ZMod.val_natCast]
  exact ((Nat.mod_modEq _ _).symm.mul_left' _).add_left _

end
end Extreme
