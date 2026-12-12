import ExtremeStopping.Inverse.Pack

/-! # Sampling many distinct residual translations at a fixed clock -/
namespace Extreme
open CollatzEntropyBlock Real Finset
open scoped Classical
noncomputable section

theorem shift_subset {A W : Lot} {l s n x : ℕ} {k e : ℝ} (y : Block n)
    (h : A ⊆ W) (hl : ∀ w ∈ A, w.length = l ∧ clk w = s ∧ Legal w x)
    (hs : 2^s ≤ 3^n)
    (hcard : exp (k*n) ≤ A.card)
    (hbig : (W.card:ℝ) * exp (-(e*n)) ≤ A.card)
    (P : Block n → Prop) (hp : ∀ w ∈ A, P (residual x w y)) :
    ∃ K : Finset (Block n), K.Nonempty ∧ K ⊆ W.image (offset n x) ∧
      k*n ≤ log K.card ∧ log (W.image (offset n x)).card ≤ log K.card + e*n ∧
      ∀ z ∈ K, P (z + scale n s y) := by
  let K := A.image (offset n x)
  have eq : K.card = A.card := card_image_of_injOn (offset_inj hl hs)
  have pos : (0:ℝ)<K.card := by rw [eq]; exact (exp_pos _).trans_le hcard
  have hne := card_pos.mp (by exact_mod_cast pos : 0 < K.card)
  have sub : K ⊆ W.image (offset n x) := image_mono _ h
  have hw := card_pos.mpr (hne.mono sub)
  have hw' : (0:ℝ) < (W.image (offset n x)).card := by exact_mod_cast hw
  refine ⟨K,hne,sub,(le_log_iff_exp_le pos).mpr (by rw [eq]; exact hcard),?_,?_⟩
  · have hi : ((W.image (offset n x)).card:ℝ) * exp (-(e*n)) ≤ K.card := by
      rw [eq]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (W.image (offset n x)).card ≤ W.card from card_image_le))
        (exp_pos _).le).trans hbig
    have ht := log_le_log (mul_pos hw' (exp_pos _)) hi
    rw [log_mul hw'.ne' (exp_pos _).ne',log_exp] at ht
    linarith
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← (hl w hw).2.1]
    exact hp w hw

end
end Extreme
