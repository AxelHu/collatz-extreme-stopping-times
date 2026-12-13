import FiveTree.Inverse.Pack
import FiveTree.Quota.Trim
import FiveTree.Quota.Quota

/-!
# Finite inverse words with a linear clock cap and a prescribed quota
The actual lot is chosen from the entire finite feasible family, so the
choice can depend only on the residue and does not need a separate tie rule.
-/

namespace Five
open Finset
open scoped Classical
noncomputable section

def Cheap (C n x : ℕ) (w : Word) : Prop :=
  w.length = n ∧ clk w ≤ C*n ∧ Legal w x

private theorem bounded_pool (M n : ℕ) :
    ∃ A : Lot, ∀ w : Word, w.length = n → clk w ≤ M → w ∈ A := by
  induction n with
  | zero =>
    refine ⟨{[]}, fun w hw _ => ?_⟩
    rw [List.length_eq_zero_iff.mp hw]
    exact mem_singleton_self _
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    let L := ((range (M+1)) ×ˢ (univ : Finset (Fin 4))).image (fun p => Letter.mk p.1 p.2)
    refine ⟨(L ×ˢ A).image (fun p => p.1 :: p.2), ?_⟩
    rintro (_|⟨b,w⟩) hl hc
    · simp at hl
    rw [clk_cons] at hc
    rw [List.length_cons] at hl
    have hbk : b.k < M+1 := by unfold cost at hc; omega
    have hb : b ∈ L := mem_image.mpr ⟨(b.k,b.e),mem_product.mpr
      ⟨mem_range.mpr hbk,mem_univ _⟩,rfl⟩
    exact mem_image.mpr ⟨(b,w),mem_product.mpr ⟨hb,hA w (by omega) (by omega)⟩,rfl⟩

theorem cheap_finite (C n x : ℕ) : ∃ A : Lot, ∀ w, w ∈ A ↔ Cheap C n x w := by
  obtain ⟨U,hU⟩ := bounded_pool (C*n) n
  refine ⟨U.filter (Cheap C n x), ?_⟩
  intro w
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨hU w h.1 h.2.1,h⟩⟩

def cheapLot (C n x : ℕ) : Lot := (cheap_finite C n x).choose

theorem mem_cheapLot {C n x : ℕ} {w : Word} : w ∈ cheapLot C n x ↔ Cheap C n x w :=
  (cheap_finite C n x).choose_spec w

theorem cheap_congr {n x y : ℕ} (h : x ≡ y [MOD 5^n]) (C : ℕ) (w : Word) :
    Cheap C n x w ↔ Cheap C n y w := by
  unfold Cheap
  exact and_congr_right fun hl => and_congr_right fun _ => legal_congr w (by rwa [hl])

theorem cheapLot_congr {n x y : ℕ} (h : x ≡ y [MOD 5^n]) (C : ℕ) :
    cheapLot C n x = cheapLot C n y := by
  ext w
  rw [mem_cheapLot,mem_cheapLot,cheap_congr h]

/-- Four continuations can be obtained by shifting the least
representative by one period at a time. -/
theorem four_letters (x : ℕ) :
    ∃ A : Lot, A.card = 4 ∧ ∀ w ∈ A, w.length = 1 ∧ clk w ≤ 77 ∧ Legal w x := by
  have h : ∀ r : Fin 5, ∃ c : Fin 5, ∀ i : Fin 4,
      Legal [⟨c.val+5*i.val,0⟩] r.val := by
    unfold Legal Link
    decide
  obtain ⟨c,hc⟩ := h ⟨x%5, by omega⟩
  let f := fun i : Fin 4 => [Letter.mk (c.val+5*i.val) 0]
  have hi : Function.Injective f := by
    intro i j he
    simp [f] at he
    exact Fin.ext (by omega)
  refine ⟨univ.image f, by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact ⟨rfl,by simp [f,clk,cost,tailCost]; omega,
    (legal_congr (f i) (Nat.mod_modEq x 5)).mp (hc i)⟩

/-- Every residue admits at least four choices per digit even under cap 77. -/
theorem cheapLot_card {C : ℕ} (hC : 77 ≤ C) (n x : ℕ) :
    4^n ≤ (cheapLot C n x).card := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    apply card_pos.mpr
    refine ⟨[],mem_cheapLot.mpr ⟨rfl,by simp,?_⟩⟩
    simp [Legal,Link,Nat.ModEq]
  | succ n ih =>
    obtain ⟨A,hcard,hA⟩ := four_letters x
    let B : Word → Lot := fun w => cheapLot C n (offset n x w).val
    have hs : stack A B ⊆ cheapLot C (n+1) x := by
      intro z hz
      obtain ⟨w,hw,v,hv,rfl⟩ := mem_stack.mp hz
      obtain ⟨hl,hc,hx⟩ := hA w hw
      obtain ⟨hvlen,hvc,hleg⟩ := mem_cheapLot.mp hv
      apply mem_cheapLot.mpr
      refine ⟨?_,?_,?_⟩
      · rw [List.length_append, hl, hvlen, add_comm]
      · rw [clk_append, Nat.mul_succ]; omega
      · have ht : Link w x v.length (offset n x w).val := by
          rw [hvlen]
          exact hx.offset_link n
        exact ht.append_iff.mpr hleg
    apply le_trans _ (card_le_card hs)
    rw [card_stack (l:=1) (fun w hw => (hA w hw).1)]
    calc
      4^(n+1) = ∑ _w ∈ A, 4^n := by rw [sum_const,smul_eq_mul,hcard,pow_succ']
      _ ≤ _ := sum_le_sum fun w _ => ih (offset n x w).val

theorem cheapLot_quota {C B : ℕ} (hC : 77 ≤ C) (hB : 0 < B) (n x : ℕ) :
    quota B n ≤ (cheapLot C n x).card :=
  (quota_le_pow hB n).trans (cheapLot_card hC n x)

private def trimChoice (A : Lot) (q : ℕ) : Lot :=
  if h : 0 < q ∧ q ≤ A.card then
    (best_mean A (fun w => (clk w : ℝ)) h.1 h.2).choose
  else ∅

def bestLot (C B n x : ℕ) : Lot := trimChoice (cheapLot C n x) (quota B n)

private theorem bestLot_spec {C B : ℕ} (hC : 77 ≤ C) (hB : 0 < B) (n x : ℕ) :
    bestLot C B n x ⊆ cheapLot C n x ∧ (bestLot C B n x).card = quota B n ∧
    ∀ F : Lot, F ⊆ cheapLot C n x → quota B n ≤ F.card →
      (F.card : ℝ) * (∑ w ∈ bestLot C B n x, (clk w : ℝ)) ≤
        quota B n * (∑ w ∈ F, (clk w : ℝ)) := by
  have h := cheapLot_quota hC hB n x
  unfold bestLot trimChoice
  rw [dif_pos (And.intro (quota_pos B n) h)]
  exact (best_mean (cheapLot C n x) (fun w => (clk w : ℝ)) (quota_pos B n) h).choose_spec

theorem bestLot_card {C B : ℕ} (hC : 77 ≤ C) (hB : 0 < B) (n x : ℕ) :
    (bestLot C B n x).card = quota B n :=
  (bestLot_spec hC hB n x).2.1

theorem bestLot_cheap {C B n x : ℕ} {w : Word} (hC : 77 ≤ C) (hB : 0 < B)
    (hw : w ∈ bestLot C B n x) : Cheap C n x w :=
  mem_cheapLot.mp ((bestLot_spec hC hB n x).1 hw)

theorem bestLot_congr {n x y : ℕ} (h : x ≡ y [MOD 5^n]) (C B : ℕ) :
    bestLot C B n x = bestLot C B n y := by
  rw [bestLot,bestLot,cheapLot_congr h]

def meanPrice (C B n x : ℕ) : ℝ :=
  (∑ w ∈ bestLot C B n x, (clk w : ℝ)) / (quota B n : ℝ)

theorem quota_pos_real (B n : ℕ) : (0 : ℝ) < quota B n := by
  exact_mod_cast quota_pos B n

theorem meanPrice_nonneg (C B n x : ℕ) : 0 ≤ meanPrice C B n x :=
  div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (quota_pos_real B n).le

theorem meanPrice_mul (C B n x : ℕ) :
    meanPrice C B n x * (quota B n : ℝ) = ∑ w ∈ bestLot C B n x, (clk w : ℝ) :=
  div_mul_cancel₀ _ (quota_pos_real B n).ne'

theorem quota_mul_meanPrice (C B n x : ℕ) :
    (quota B n : ℝ) * meanPrice C B n x = ∑ w ∈ bestLot C B n x, (clk w : ℝ) := by
  rw [mul_comm, meanPrice_mul]

theorem meanPrice_le {C B : ℕ} (hC : 77 ≤ C) (hB : 0 < B) (n x : ℕ) :
    meanPrice C B n x ≤ (C : ℝ)*n := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B n)).mp
  rw [quota_mul_meanPrice]
  calc
    _ ≤ ∑ _w ∈ bestLot C B n x, (C : ℝ)*n := by
      apply sum_le_sum
      intro w hw
      exact_mod_cast (bestLot_cheap hC hB hw).2.1
    _ = _ := by rw [sum_const,nsmul_eq_mul,bestLot_card hC hB]

theorem meanPrice_best {C B n x : ℕ} {F : Lot} (hC : 77 ≤ C) (hB : 0 < B)
    (hF : ∀ w ∈ F, Cheap C n x w) (hq : quota B n ≤ F.card) :
    (F.card : ℝ) * meanPrice C B n x ≤ ∑ w ∈ F, (clk w : ℝ) := by
  apply (mul_le_mul_iff_right₀ (quota_pos_real B n)).mp
  rw [mul_left_comm,quota_mul_meanPrice]
  exact (bestLot_spec hC hB n x).2.2 F (fun w hw => mem_cheapLot.mpr (hF w hw)) hq

theorem meanPrice_congr {n x y : ℕ} (h : x ≡ y [MOD 5^n]) (C B : ℕ) :
    meanPrice C B n x = meanPrice C B n y := by
  rw [meanPrice,meanPrice,bestLot_congr h]

end
end Five
