import ExtremeStopping.Inverse.Residue

/-!
# Trees of fibres

Distinct low words of a common length give disjoint sets of concatenations.
This is the source of both normalization and the average clock inequality.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset
open scoped Classical
noncomputable section

abbrev Lot := Finset Word

def stack (A : Lot) (B : Word → Lot) : Lot :=
  A.biUnion (fun w => (B w).image (fun v => w ++ v))

theorem mem_stack {A : Lot} {B : Word → Lot} {z : Word} :
    z ∈ stack A B ↔ ∃ w ∈ A, ∃ v ∈ B w, w ++ v = z := by
  simp [stack]

theorem cut_eq {w w' v v' : Word} (hl : w.length = w'.length)
    (h : w ++ v = w' ++ v') : w = w' ∧ v = v' := by
  have h1 := congrArg (List.take w.length) h
  rw [List.take_left,hl,List.take_left] at h1
  subst w'
  exact ⟨rfl,List.append_cancel_left h⟩

theorem split_stack {A : Lot} {l : ℕ} (ha : ∀ w ∈ A, w.length = l) (B : Word → Lot) :
    (A : Set Word).PairwiseDisjoint fun w => (B w).image (fun v => w ++ v) := by
  intro w hw z hz ne
  exact disjoint_left.mpr fun t ht ht' => by
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    obtain ⟨u,_,e⟩ := mem_image.mp ht'
    exact ne (cut_eq ((ha _ hw).trans (ha _ hz).symm) e.symm).1

theorem card_stack {A : Lot} {l : ℕ} (ha : ∀ w ∈ A, w.length = l) (B : Word → Lot) :
    (stack A B).card = ∑ w ∈ A, (B w).card := by
  rw [stack,card_biUnion (split_stack ha B)]
  exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ => List.append_cancel_left)

theorem sum_stack {A : Lot} {l : ℕ} (ha : ∀ w ∈ A, w.length = l) (B : Word → Lot)
    (f : Word → ℝ) :
    ∑ z ∈ stack A B, f z = ∑ w ∈ A, ∑ v ∈ B w, f (w ++ v) := by
  rw [stack,sum_biUnion (split_stack ha B)]
  exact sum_congr rfl fun _ _ => sum_image (fun _ _ _ _ => List.append_cancel_left)

/-- Uniform product of two lots. -/
def pack (A B : Lot) := stack A (fun _ => B)

theorem mem_pack {A B : Lot} {z : Word} :
    z ∈ pack A B ↔ ∃ w ∈ A, ∃ v ∈ B, w ++ v = z := mem_stack

theorem pack_card {A : Lot} {l : ℕ} (ha : ∀ w ∈ A, w.length = l) (B : Lot) :
    (pack A B).card = A.card*B.card := by
  rw [pack,card_stack ha,sum_const,smul_eq_mul]

@[simp] theorem pack_nil_left (A : Lot) : pack {[]} A = A := by
  ext z
  simp [mem_pack]

@[simp] theorem pack_nil_right (A : Lot) : pack A {[]} = A := by
  ext z
  simp [mem_pack]

theorem pack_assoc (A B C : Lot) : pack (pack A B) C = pack A (pack B C) := by
  ext z
  simp only [mem_pack]
  constructor
  · rintro ⟨_,⟨w,hw,v,hv,rfl⟩,u,hu,rfl⟩
    exact ⟨w,hw,v ++ u,⟨v,hv,u,hu,rfl⟩,by simp⟩
  · rintro ⟨w,hw,_,⟨v,hv,u,hu,rfl⟩,rfl⟩
    exact ⟨w ++ v,⟨w,hw,v,hv,rfl⟩,u,hu,by simp⟩

/-- Restricting a homogeneous tree to one low residue. -/
def meet (A : Lot) (x : ℕ) := A.filter (fun w => Legal w x)

theorem mem_meet {A : Lot} {x : ℕ} {w : Word} :
    w ∈ meet A x ↔ w ∈ A ∧ Legal w x := mem_filter

theorem meet_congr {A : Lot} {l x z : ℕ} (ha : ∀ w ∈ A, w.length = l)
    (he : x ≡ z [MOD 3^l]) : meet A x = meet A z := by
  ext w
  rw [mem_meet,mem_meet]
  exact and_congr_right fun hw => legal_congr w (by rwa [ha _ hw])

theorem meet_pack {A B : Lot} {l n : ℕ} (ha : ∀ w ∈ A, w.length = l)
    (hb : ∀ v ∈ B, v.length = n) (x : ℕ) (y : Block n) :
    meet (pack A B) (x + 3^l*y.val) =
      stack (meet A x) (fun w => meet B (residual x w y).val) := by
  ext z
  rw [mem_meet,mem_pack,mem_stack]
  constructor
  · rintro ⟨⟨w,hw,v,hv,rfl⟩,h⟩
    rw [← ha w hw,legal_append (hb v hv)] at h
    exact ⟨w,mem_meet.mpr ⟨hw,h.1⟩,v,mem_meet.mpr ⟨hv,h.2⟩,rfl⟩
  · rintro ⟨w,hw,v,hv,rfl⟩
    obtain ⟨hw,hx⟩ := mem_meet.mp hw
    obtain ⟨hv,hz⟩ := mem_meet.mp hv
    exact ⟨⟨w,hw,v,hv,rfl⟩,by rw [← ha w hw,legal_append (hb v hv)]; exact ⟨hx,hz⟩⟩

theorem card_meet_pack {A B : Lot} {l n : ℕ} (ha : ∀ w ∈ A, w.length = l)
    (hb : ∀ v ∈ B, v.length = n) (x : ℕ) (y : Block n) :
    (meet (pack A B) (x + 3^l*y.val)).card =
      ∑ w ∈ meet A x, (meet B (residual x w y).val).card := by
  rw [meet_pack ha hb]
  exact card_stack (l:=l) (fun w hw => ha w (mem_meet.mp hw).1) _

theorem sum_meet_card {A : Lot} {l : ℕ} (ha : ∀ w ∈ A, w.length = l) :
    ∑ x : Block l, (meet A x.val).card = A.card := by
  let f (w : Word) := (out w 0 0 : Block l)
  have h (x : Block l) : meet A x.val = A.filter (fun w => f w = x) := by
    apply filter_congr
    intro w hw
    unfold Legal
    rw [← out_eq_mod w 0 0 x.val]
    rw [ha _ hw,Nat.add_zero,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp_rw [h]
  exact sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)

end
end Extreme
