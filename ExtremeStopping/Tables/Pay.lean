import ExtremeStopping.Tables.Book
import ExtremeStopping.Tables.Menu

/-!
# A single paid menu transports a whole extension fibre
The displacement used below depends on the previous clock, never on the
particular low word.  In particular it also works after restriction to
an arbitrary subfamily of the homogeneous prefix lot.
-/

namespace Extreme
open CollatzEntropyBlock Finset
open scoped Classical
noncomputable section

private def paidBatch {d s M : ℕ} {E : Finset (Letter × Word)} (hc : E.card = M)
    (hE : ∀ a ∈ E, a.2.length + 2 = d ∧ 1 + cost a.1 + clk a.2 = s)
    {Q k : ℕ} (hQ : Q ≤ 3^d) (hk : k ≤ Q) : Batch d M (s+2*3^d) where
  A := E.image (fun a => pair a.1 a.2 Q k)
  S := s + 2*Q
  size := (pair_image_card E Q k).trans hc
  cap := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hQ) s
  ok := (pair_menu hE hk).2

/-- Passing to the hidden labels is an exact count, even after conditioning
on the output residue. -/
private theorem pair_fibre_card (E : Finset (Letter × Word)) (Q k z : ℕ) :
    (meet (E.image (fun a => pair a.1 a.2 Q k)) z).card =
    (E.filter (fun a => Legal (pair a.1 a.2 Q k) z)).card := by
  rw [← pair_image_card (E.filter (fun a => Legal (pair a.1 a.2 Q k) z)) Q k]
  apply congrArg Finset.card
  ext w
  rw [mem_meet,mem_image,mem_image]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact ⟨a,mem_filter.mpr ⟨ha,h⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,(mem_filter.mp ha).1,rfl⟩,(mem_filter.mp ha).2⟩

private theorem paid_correct {d k x y : ℕ} {b : Letter} {w : Word}
    (hw : w.length + 2 = d) (hk : k < 3^d)
    (hxy : x + delta d k ≡ y [MOD 3^d]) (h : Legal (pair b w 0 0) x) :
    Legal (pair b w (3^d) k) y := by
  subst d
  have ht := (pair_trigger_iff b w x).mpr h
  have hc := Link.correct hk.le hk.le ht
  exact (legal_congr (pair b w (3^(w.length+2)) k) hxy).mp hc

/-- The transport loses no hidden labels. For the reverse implication
use a legal base output and uniqueness of its corrected residue. -/
private theorem paid_iff {d k x y : ℕ} {b : Letter} {w : Word}
    (hw : w.length + 2 = d) (hk : k < 3^d)
    (hxy : x + delta d k ≡ y [MOD 3^d]) :
    Legal (pair b w 0 0) x ↔ Legal (pair b w (3^d) k) y := by
  refine ⟨paid_correct hw hk hxy,?_⟩
  intro hy
  have h₀ := legal_out (pair b w 0 0)
  have h₁ := paid_correct hw hk Nat.ModEq.rfl h₀
  have he := legal_unique h₁ hy
  rw [pair_length,hw] at he
  have h := Nat.ModEq.add_right_cancel' (delta d k) (he.trans hxy.symm)
  exact (legal_congr (pair b w 0 0) (by rwa [pair_length,hw])).mp h₀

/-- A single displacement suffices for every low word at this clock, since
the offset cancels from the difference of its two residuals. -/
private theorem paid_shift {d : ℕ} (S : ℕ) (i j : Block d) :
    ∃ k < 3^d, ∀ x : ℕ, ∀ w : Word, clk w = S →
      (residual x w i).val + delta d k ≡ (residual x w j).val [MOD 3^d] := by
  obtain ⟨k,hk,he⟩ := delta_onto (r:=d) (t:=(scale d S j - scale d S i).val)
  have hd : (delta d k : Block d) = scale d S j - scale d S i := by
    rw [← ZMod.natCast_eq_natCast_iff] at he
    exact he.trans (ZMod.natCast_zmod_val _)
  refine ⟨k,hk,?_⟩
  intro x w hw
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,hd,residual,residual,hw,add_assoc,add_sub_cancel]

/-- At a fixed prefix clock and digit pair, the same batch works for
*every* choice of prefix family and lower target, with exact equality. -/
theorem correction_menu_exact {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    ∃ A : Batch d ((s-2).choose (d-2)) (s+2*3^d), A.S = s ∧
    ∀ S : ℕ, ∀ i j : Block d, ∃ B : Batch d ((s-2).choose (d-2)) (s+2*3^d),
      B.S = s + (if i = j then 0 else 2*3^d) ∧
      ∀ F : Lot, ∀ l x : ℕ, (∀ w ∈ F, w.length = l ∧ clk w = S) →
        (meet (pack F A.A) (x+3^l*i.val)).card = (meet (pack F B.A) (x+3^l*j.val)).card := by
  obtain ⟨E,hc,hE⟩ := base_menu hd hs
  let A := paidBatch hc hE (Nat.zero_le (3^d)) (Nat.zero_le 0)
  refine ⟨A,rfl,?_⟩
  intro S i j
  by_cases hij : i = j
  · subst j
    exact ⟨A,by rw [if_pos rfl]; rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨k,hk,hshift⟩ := paid_shift S i j
  let B := paidBatch hc hE (le_refl (3^d)) hk.le
  refine ⟨B, by rw [if_neg hij]; rfl, ?_⟩
  intro F l x hF
  have hf : ∀ w ∈ F, w.length = l := fun w hw => (hF w hw).1
  have ha : ∀ v ∈ A.A, v.length = d := fun v hv => (A.ok v hv).1
  have hb : ∀ v ∈ B.A, v.length = d := fun v hv => (B.ok v hv).1
  rw [card_meet_pack hf ha,card_meet_pack hf hb]
  apply sum_congr rfl
  intro w hw
  have hxy := hshift x w (hF w (mem_meet.mp hw).1).2
  dsimp only [A,B,paidBatch]
  rw [pair_fibre_card,pair_fibre_card]
  apply congrArg Finset.card
  exact filter_congr fun a ha' => paid_iff (hE a ha').1 hk hxy

/-- For a mismatch we charge a fixed 2·3^d and move the whole fibre
simultaneously; a match requires no charge at all. -/
theorem correction_menu {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    ∃ A : Batch d ((s-2).choose (d-2)) (s+2*3^d), A.S = s ∧
    ∀ F : Lot, ∀ l S x : ℕ, (∀ w ∈ F, w.length = l ∧ clk w = S) →
    ∀ i j : Block d, ∃ B : Batch d ((s-2).choose (d-2)) (s+2*3^d),
      B.S = s + (if i = j then 0 else 2*3^d) ∧
      (meet (pack F A.A) (x+3^l*i.val)).card ≤ (meet (pack F B.A) (x+3^l*j.val)).card := by
  obtain ⟨A,hA,htransport⟩ := correction_menu_exact hd hs
  refine ⟨A,hA,?_⟩
  intro F l S x hF i j
  obtain ⟨B,hB,he⟩ := htransport S i j
  exact ⟨B,hB,(he F l x hF).le⟩

end
end Extreme
