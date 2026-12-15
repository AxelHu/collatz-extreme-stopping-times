import FiveTree.Tree.Step

/-! Pruned trees and exact first hits. The loss from both restrictions is polynomial. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

def unitsAt (z : ℤ) (n : ℕ) := (leaves z n).filter fun x => ¬ 5 ∣ x

def firstAt (z : ℤ) (n : ℕ) := (unitsAt z n).filter fun x => ∀ j < n, T^[j] x ≠ z

@[simp] lemma mem_unitsAt {z x : ℤ} {n : ℕ} :
    x ∈ unitsAt z n ↔ T^[n] x = z ∧ ¬ 5 ∣ x := by simp [unitsAt]

@[simp] lemma mem_firstAt {z x : ℤ} {n : ℕ} :
    x ∈ firstAt z n ↔ T^[n] x = z ∧ ¬ 5 ∣ x ∧ ∀ j < n, T^[j] x ≠ z := by
  simp [firstAt,and_assoc]

/-- A root divisible by five, including zero, has only its all-even branch. -/
theorem divisible_fibre {z : ℤ} (hz : 5 ∣ z) (n : ℕ) :
    leaves z n = {2^n*z} := by
  ext x
  rw [mem_leaves, mem_singleton]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ', mul_assoc]
    constructor
    · intro h
      by_cases he : x%2=0
      · rw [← h]; exact T_even he
      · have hd : 5 ∣ T x := h.symm ▸ dvd_mul_of_dvd_right hz _
        have ho := T_odd he
        omega
    · intro h
      rw [h,T_double]

private lemma double_unit {x : ℤ} (hx : ¬ 5 ∣ x) : ¬ 5 ∣ 2*x := by
  intro h
  obtain ⟨y,hy⟩ := h
  exact hx ⟨x-2*y, by omega⟩

lemma units_mono (z : ℤ) : Monotone (fun n => (unitsAt z n).card) := by
  refine monotone_nat_of_le_succ fun n => ?_
  apply card_le_card_of_injOn (fun x => 2*x)
  · intro x hx
    obtain ⟨h,hx⟩ := mem_unitsAt.mp hx
    exact mem_unitsAt.mpr ⟨by rw [Function.iterate_succ_apply,T_double,h],double_unit hx⟩
  · intro x _ y _ h
    dsimp at h
    omega

lemma full_vs_units {z : ℤ} (hz : ¬ 5 ∣ z) (n : ℕ) :
    (leaves z n).card ≤ (n+1)*(unitsAt z n).card := by
  induction n with
  | zero =>
    have h : unitsAt z 0 = {z} := by ext; simp; intro h; rw [h]; exact hz
    simp [leaves,h]
  | succ n ih =>
    have hsub : leaves z (n+1) ⊆
        (leaves z n).image (fun x => 2*x) ∪
        (unitsAt z n).image (fun x => (2*x-1)/5) := by
      intro y hy
      rw [mem_leaves, Function.iterate_succ_apply] at hy
      rw [mem_union,mem_image,mem_image]
      by_cases he : y%2=0
      · exact Or.inl ⟨T y,mem_leaves.mpr hy,(T_even he).symm⟩
      · have ho := T_odd he
        exact Or.inr ⟨T y,mem_unitsAt.mpr ⟨hy, by omega⟩, by omega⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans ?_))
    rw [Nat.add_mul n.succ 1,one_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (units_mono z (Nat.le_succ n))))
      (units_mono z (Nat.le_succ n))

/-- Doubling a first hit extends the time by one, except possibly at the root itself. -/
lemma first_successor (z : ℤ) (n : ℕ) :
    (firstAt z n).card ≤ (firstAt z (n+1)).card + 1 := by
  refine le_trans (b := (insert z (firstAt z (n+1))).card) ?_ (card_insert_le _ _)
  apply card_le_card_of_injOn (fun x => 2*x)
  · intro x hx
    obtain ⟨h,hx,hf⟩ := mem_firstAt.mp hx
    rw [mem_coe,mem_insert]
    by_cases he : 2*x = z
    · exact Or.inl he
    refine Or.inr (mem_firstAt.mpr ⟨by rw [Function.iterate_succ_apply,T_double,h],
      double_unit hx, ?_⟩)
    intro j hj
    cases j with
    | zero => exact he
    | succ j => rw [Function.iterate_succ_apply,T_double]; exact hf j (by omega)
  · intro x _ y _ h
    dsimp at h
    omega

lemma units_vs_first (z : ℤ) (n : ℕ) :
    (unitsAt z n).card ≤ (n+1)*((firstAt z n).card+n) := by
  have hsub : unitsAt z n ⊆ (range (n+1)).biUnion (firstAt z) := by
    intro x hx
    obtain ⟨hit,hx⟩ := mem_unitsAt.mp hx
    have h : ∃ j : ℕ, T^[j] x = z := ⟨n,hit⟩
    exact mem_biUnion.mpr ⟨Nat.find h,mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' h hit)),
      mem_firstAt.mpr ⟨Nat.find_spec h,hx,fun _ hj => Nat.find_min h hj⟩⟩
  have hm : Monotone (fun j => (firstAt z j).card+j) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have := first_successor z j
    omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ range (n+1), ((firstAt z n).card+n) :=
      sum_le_sum fun j hj => (Nat.le_add_right _ j).trans (hm (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

theorem full_vs_first {z : ℤ} (hz : ¬ 5 ∣ z) (n : ℕ) :
    (leaves z n).card ≤ (n+1)^2 * ((firstAt z n).card+n) := by
  rw [sq, mul_assoc]
  exact (full_vs_units hz n).trans (Nat.mul_le_mul_left _ (units_vs_first z n))

end
end Five
