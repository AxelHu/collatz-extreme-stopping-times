import ExtremeStopping.Quota.Typical

/-!
# A trimmed mean as a price

Use q(n)=2^ceil(n/B), not a separate limiting rate for each quantile.
Concatenating q(l) prefix candidates with q(n) cheapest completions each
gives at least q(l+n) distinct candidates. This submean property passes
directly to the positive telescoping gains, without continuity points.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

variable {C B : ℕ}

def trimmed (hC : 11 ≤ C) (hB : 0 < B) : Price Unit where
  score := fun _ => meanPrice C B
  allowed := fun _ => True
  C := C
  pos := by exact_mod_cast (show 0 < C by omega)
  base := fun _ x => le_antisymm (by simpa using meanPrice_le hC hB 0 x)
    (meanPrice_nonneg _ _ _ _)
  congr := fun _ _ _ _ h => meanPrice_congr h _ _
  step := fun _ => meanPrice_step hC hB

theorem trimmed_gain (hC : 11 ≤ C) (hB : 0 < B) (l x : ℕ) {n : ℕ} (y : Block n) :
    (quota B l : ℝ) * (trimmed hC hB).gain n () l x y ≤
      ∑ w ∈ bestLot C B l (x%3^l), meanPrice C B n (residual (x%3^l) w y).val := by
  have h := meanPrice_add hC hB l (x%3^l) y
  change _ * max 0 (_ - meanPrice C B l x) ≤ _
  rw [← meanPrice_congr (Nat.mod_modEq x (3^l)) C B,
    mul_max_of_nonneg _ _ (quota_pos_real B l).le,mul_zero]
  exact max_le (sum_nonneg fun w _ => meanPrice_nonneg _ _ _ _) h

theorem trimmed_cap (hC : 11 ≤ C) (hB : 0 < B) {n : ℕ} {A : ℝ}
    (cap : ∀ z : ℕ, meanPrice C B n z ≤ A) (l x : ℕ) (y : Block n) :
    (trimmed hC hB).gain n () l x y ≤ A := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B l)).mp
  refine (trimmed_gain hC hB l x y).trans ?_
  calc
    _ ≤ ∑ _w ∈ bestLot C B l (x%3^l), A := sum_le_sum fun _ _ => cap _
    _ = _ := by rw [sum_const,nsmul_eq_mul,bestLot_card hC hB]

theorem trimmed_average (hC : 11 ≤ C) (hB : 0 < B) (n l x : ℕ) :
    (∑ y, (trimmed hC hB).gain n () l x y) ≤
      ∑ z : Block n, meanPrice C B n z.val := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B l)).mp
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) (fun y _ => trimmed_gain hC hB l x y)).trans ?_
  have h (w : Word) : (∑ y : Block n, meanPrice C B n (residual (x%3^l) w y).val) =
      ∑ z : Block n, meanPrice C B n z.val :=
    Equiv.sum_comp (residualEquiv (x%3^l) w) (fun z : Block n => meanPrice C B n z.val)
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,bestLot_card hC hB]

theorem trimmed_saving (hC : 11 ≤ C) (hB : 0 < B) {a w : ℝ} (hw : w < a)
    (typ : Typical C B w) (env : (trimmed hC hB).Envelope a) : (trimmed hC hB).Saving a := by
  refine ⟨a-w,sub_pos.mpr hw,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := env.1 e he
  obtain ⟨n,hn,h⟩ := typ (N+1)
  refine ⟨n,by omega,?_⟩
  rintro ⟨⟩ l x
  rw [sub_sub_cancel]
  exact ⟨trimmed_cap hC hB (hN n (by omega) trivial ()) l x,
    (trimmed_average hC hB n l x).trans h⟩

end
end Extreme
