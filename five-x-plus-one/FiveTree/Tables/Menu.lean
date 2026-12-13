import FiveTree.Inverse.Correction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Count the fixed-price menu and its corrected copies
The first letter is fixed to have price 1.  The second letter is recorded
separately from the tail in order to apply the two-letter correction map.
-/
namespace Five

private def unitLetter : Letter := ⟨0, 0⟩

private def menuSucc (a : Letter) : Letter := letter (cost a + 1)

private theorem menuSucc_cost (b : Letter) : cost (menuSucc b) = cost b + 1 :=
  letter_cost (by omega)

private theorem menuSucc_inj : Function.Injective menuSucc := by
  intro a b h
  apply cost_inj
  have p := congrArg cost h
  simpa only [menuSucc_cost,Nat.add_right_cancel_iff] using p

private theorem letter_cases (b : Letter) : b = unitLetter ∨ ∃ c, menuSucc c = b := by
  by_cases h : cost b = 1
  · exact Or.inl (cost_inj (show cost b = cost unitLetter from h))
  · have e := cost_pos b
    right
    refine ⟨letter (cost b-1),cost_inj ?_⟩
    rw [menuSucc_cost,letter_cost (by omega)]
    omega

private theorem unitLetter_cost : cost unitLetter = 1 := rfl

private theorem eq_unitLetter_of_cost {b : Letter} (h : cost b = 1) : b = unitLetter := by
  rcases letter_cases b with h'|⟨c,rfl⟩
  · exact h'
  · rw [menuSucc_cost] at h
    have := cost_pos c
    omega

private def bump (a : Letter × Word) : Letter × Word := (menuSucc a.1,a.2)
private def extend (a : Letter × Word) : Letter × Word := (unitLetter,a.1 :: a.2)

private theorem bump_inj : Function.Injective bump := by
  rintro ⟨b,w⟩ ⟨c,v⟩ h
  simp only [bump, Prod.mk.injEq] at h ⊢
  exact ⟨menuSucc_inj h.1, h.2⟩

private theorem extend_inj : Function.Injective extend := by
  rintro ⟨b,w⟩ ⟨c,v⟩ h
  simpa [extend] using h

private theorem menu_disjoint (E F : Finset (Letter × Word)) :
    Disjoint (E.image extend) (F.image bump) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,_,h⟩ := Finset.mem_image.mp hb
  have he : cost (menuSucc y.1) = cost unitLetter := congrArg (fun z => cost z.1) h
  rw [menuSucc_cost, unitLetter_cost] at he
  have := cost_pos y.1
  omega

private def menu : ℕ → ℕ → Finset (Letter × Word)
  | 0, 0 => {(unitLetter,[])}
  | 0, _+1 => ∅
  | n+1, 0 => (menu n 0).image bump
  | n+1, r+1 => (menu n r).image extend ∪ (menu n (r+1)).image bump

private theorem menu_card (n r : ℕ) : (menu n r).card = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> simp [menu]
  | succ n ih =>
    cases r with
    | zero =>
      rw [menu, Finset.card_image_of_injective _ bump_inj, ih, Nat.choose_zero_right,
        Nat.choose_zero_right]
    | succ r =>
      rw [menu, Finset.card_union_of_disjoint (menu_disjoint _ _),
        Finset.card_image_of_injective _ extend_inj, Finset.card_image_of_injective _ bump_inj,
        ih, ih, Nat.choose_succ_succ]

private theorem menu_mem (n r : ℕ) (b : Letter) (w : Word) :
    (b,w) ∈ menu n r ↔ w.length = r ∧ cost b + clk w = n+1 := by
  induction n generalizing r b w with
  | zero =>
    constructor
    · intro h
      cases r with
      | zero =>
        rw [menu, Finset.mem_singleton] at h
        cases h
        exact ⟨rfl,rfl⟩
      | succ r => simp [menu] at h
    · rintro ⟨hl,hc⟩
      have := cost_pos b
      cases w with
      | nil =>
        simp only [clk_nil, add_zero] at hc
        subst r
        rw [eq_unitLetter_of_cost hc, List.length_nil, menu]
        exact Finset.mem_singleton_self _
      | cons c v =>
        rw [clk_cons] at hc
        have := cost_pos c
        omega
  | succ n ih =>
    have hbump : (b,w) ∈ (menu n r).image bump ↔
        1 < cost b ∧ w.length = r ∧ cost b + clk w = n+1+1 := by
      constructor
      · intro h
        obtain ⟨⟨c,v⟩,hc,he⟩ := Finset.mem_image.mp h
        change (menuSucc c,v) = (b,w) at he
        obtain ⟨hl,hc'⟩ := (ih r c v).mp hc
        cases he
        rw [menuSucc_cost]
        have := cost_pos c
        exact ⟨by omega, hl, by omega⟩
      · rintro ⟨hp,hl,hc⟩
        rcases letter_cases b with rfl|⟨c,rfl⟩
        · rw [unitLetter_cost] at hp
          omega
        · rw [menuSucc_cost] at hc
          exact Finset.mem_image.mpr ⟨(c,w),(ih r c w).mpr ⟨hl,by omega⟩,rfl⟩
    cases r with
    | zero =>
      rw [menu, hbump]
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      obtain ⟨hl,hc⟩ := h
      rw [List.length_eq_zero_iff.mp hl,clk_nil] at hc
      omega
    | succ r =>
      rw [menu, Finset.mem_union, hbump]
      constructor
      · rintro (h|h)
        · obtain ⟨⟨c,v⟩,hc,he⟩ := Finset.mem_image.mp h
          change (unitLetter,c::v) = (b,w) at he
          cases he
          obtain ⟨hl,hc'⟩ := (ih r c v).mp hc
          rw [unitLetter_cost, clk_cons, List.length_cons, hl]
          exact ⟨rfl,by omega⟩
        · exact h.2
      · rintro ⟨hl,hc⟩
        by_cases hp : 1 < cost b
        · exact Or.inr ⟨hp,hl,hc⟩
        have hb := eq_unitLetter_of_cost (show cost b = 1 by have := cost_pos b; omega)
        subst b
        cases w with
        | nil => simp at hl
        | cons c v =>
          rw [unitLetter_cost, clk_cons] at hc
          rw [List.length_cons] at hl
          exact Or.inl (Finset.mem_image.mpr
            ⟨(c,v), (ih r c v).mpr ⟨by omega,by omega⟩,rfl⟩)

/-- The menu contains exactly the required decompositions, not just a
subset of the advertised size. -/
theorem base_menu_exact {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    ∃ F : Finset (Letter × Word), F.card = (s-2).choose (d-2) ∧
      ∀ a : Letter × Word, a ∈ F ↔ a.2.length + 2 = d ∧ 1 + cost a.1 + clk a.2 = s := by
  refine ⟨menu (s-2) (d-2), menu_card _ _, ?_⟩
  rintro ⟨b,w⟩
  rw [menu_mem]
  dsimp
  omega

theorem base_menu {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    ∃ F : Finset (Letter × Word), F.card = (s-2).choose (d-2) ∧
      ∀ a ∈ F, a.2.length + 2 = d ∧ 1 + cost a.1 + clk a.2 = s := by
  obtain ⟨F,hF,hm⟩ := base_menu_exact hd hs
  exact ⟨F,hF, fun a => (hm a).mp⟩

/-- Cardinality is preserved for every fixed pair of correction parameters. -/
theorem pair_image_card (F : Finset (Letter × Word)) (Q k : ℕ) :
    (F.image (fun a => pair a.1 a.2 Q k)).card = F.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact Prod.ext (pair_injective h).1 (pair_injective h).2

/-- The same hidden menu serves all triggers and all digit corrections. -/
theorem pair_menu {d s Q k : ℕ} {F : Finset (Letter × Word)}
    (hF : ∀ a ∈ F, a.2.length + 2 = d ∧ 1 + cost a.1 + clk a.2 = s)
    (hk : k ≤ Q) :
    (F.image (fun a => pair a.1 a.2 Q k)).card = F.card ∧
      ∀ w ∈ F.image (fun a => pair a.1 a.2 Q k), w.length = d ∧ clk w = s + 4*Q := by
  refine ⟨pair_image_card _ _ _, ?_⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
  rw [pair_length, pair_clk hk, (hF a ha).2]
  exact ⟨(hF a ha).1,rfl⟩

theorem base_menu_family {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    ∃ F : Finset (Letter × Word), F.card = (s-2).choose (d-2) ∧
      (∀ a ∈ F, a.2.length + 2 = d ∧ 1 + cost a.1 + clk a.2 = s) ∧
      ∀ Q k : ℕ, k ≤ Q →
        (F.image (fun a => pair a.1 a.2 Q k)).card = (s-2).choose (d-2) ∧
        ∀ w ∈ F.image (fun a => pair a.1 a.2 Q k), w.length = d ∧ clk w = s + 4*Q := by
  obtain ⟨F,hF,hm⟩ := base_menu hd hs
  refine ⟨F,hF,hm,?_⟩
  intro Q k hk
  obtain ⟨hcard,hword⟩ := pair_menu hm hk
  exact ⟨hcard.trans hF,hword⟩

end Five
