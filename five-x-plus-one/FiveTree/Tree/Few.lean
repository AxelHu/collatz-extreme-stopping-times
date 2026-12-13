import FiveTree.Tree.Root
import FiveTree.Weighted.Bound

/-!
# A polynomial cover of every exact-depth fibre

The extra labels are the phase, number of terminal whole periods,
starting padding and auxiliary word length. No endpoint is removed.
-/

namespace Five
open Real Finset Filter
open scoped Classical
noncomputable section

theorem length_le_clk (w : Word) : w.length ≤ clk w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,clk_cons]
    have h := cost_pos a
    omega

abbrev Tag (n : ℕ) := Fin 4 × Fin (n+1) × Fin (n+1) × Fin (n+1)

def decoded (n : ℕ) (z : ℤ) (t : Tag n) : Finset ℤ :=
  (Tilt.budget n t.2.2.2.val (digits z t.1 t.2.2.2.val)).image
    (fun w => decode n z t.2.1.val w t.2.2.1.val)

theorem covered (n : ℕ) (z : ℤ) :
    leaves z n ⊆ insert (2^n*z) (univ.biUnion (decoded n z)) := by
  intro y hy
  rw [mem_leaves] at hy
  rw [mem_insert,mem_biUnion]
  rcases has_path hy with he|⟨e,k,w,r,hz,h⟩
  · exact Or.inl he
  have hn := h.1
  unfold days at hn
  have hl := length_le_clk w
  let t : Tag n := (e,⟨k,by omega⟩,⟨r,by omega⟩,⟨w.length,by omega⟩)
  right
  refine ⟨t,mem_univ _,?_⟩
  unfold decoded
  exact mem_image.mpr ⟨w,Tilt.in_budget rfl (by omega) (h.legal hz),h.decode_eq⟩

theorem counted {n : ℕ} (z : ℤ) {R : ℝ}
    (hb : ∀ l ≤ n, ∀ x, ((Tilt.budget n l x).card:ℝ) ≤ R) :
    ((leaves z n).card:ℝ) ≤ 4*((n:ℝ)+1)^3*R + 1 := by
  have h := (card_le_card (covered n z)).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1))
  refine (Nat.cast_le (α:=ℝ)).mpr h |>.trans ?_
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  have he : (∑ _ : Tag n, R) = 4*((n:ℝ)+1)^3*R := by
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  rw [←he]
  gcongr with t
  exact ((Nat.cast_le (α:=ℝ)).mpr card_image_le).trans
    (hb t.2.2.2.val (Nat.le_of_lt_succ t.2.2.2.isLt) _)

theorem polynomial {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    4*((n:ℝ)+1)^3+1 ≤ exp (e*n) := by
  filter_upwards [eventually_ge_atTop 1,eventually_linear_exp
    (show 0 < e/3 by positivity) (by norm_num : (0:ℝ)<10)] with n hn h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ 5*((n:ℝ)+1)^3 := by
      linarith only [one_le_pow₀ (by linarith only [hn'] : (1:ℝ)≤(n:ℝ)+1) (n:=3)]
    _ ≤ (2*((n:ℝ)+1))^3 := by linarith only [show 0 ≤ ((n:ℝ)+1)^3 by positivity]
    _ ≤ (10*n:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hn']) _
    _ ≤ (exp (e/3*n))^3 := pow_le_pow_left₀ (by positivity) h.le _
    _ = _ := by rw [←exp_nat_mul]; push_cast; congr 1; ring

theorem upper {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ∀ z : ℤ,
    ((leaves z n).card:ℝ) ≤ exp ((target+e)*n) := by
  have he' := half_pos he
  filter_upwards [polynomial he',Tilt.budget_bound he'] with n hp hb
  intro z
  have ht := target_pos
  refine (counted z hb).trans ?_
  calc
    _ ≤ (4*((n:ℝ)+1)^3+1)*exp ((target+e/2)*n) := by
      rw [add_mul _ 1 (exp _),one_mul]
      exact add_le_add le_rfl (one_le_exp_iff.mpr (by positivity))
    _ ≤ exp (e/2*n)*exp ((target+e/2)*n) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

end
end Five
