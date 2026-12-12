import ExtremeStopping.Intervals.Pad
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

namespace Extreme

/-- Two choices at every supplied positive odd unit, with a common clock. -/
def Branch (B H : ℕ) : Prop :=
  ∀ u, UnitOdd u → ∃ b c, Segment u b H B ∧ Segment u c H B ∧ b ≠ c

/-- A finite amount of surplus branching is enough for the slow stopping theorem. -/
def Rich (l H : ℕ) : Prop :=
  ∀ x : ℕ, ∃ F : Finset Word, 2*(H+1) < F.card ∧
    ∀ w ∈ F, w.length = l ∧ clk w + 14 ≤ H ∧ Legal w x

theorem rich_branch {l H : ℕ} (h : Rich l H) : Branch (l+2) H := by
  intro u hu
  obtain ⟨e,x,he⟩ := unit_code hu.unit
  obtain ⟨F,hcard,hF⟩ := h x
  have pre : ∀ w : F, ∃ (b : ℕ) (t : Fin (H+1)) (f : Bool),
      Segment u b H (l+2) ∧ clk w.val + ecost e = t.val + ecost f ∧
      2 ^ (clk w.val + ecost e) * u =
        bias w.val + 3 ^ l * (2 ^ ecost f * (T^[H-t.val] b)) := by
    intro w
    obtain ⟨hl,hc,hx⟩ := hF w.val w.property
    obtain ⟨a,t,f,p,ht,hp⟩ := (hx.toNative he).segment hu.odd
    have ht' : t+13 ≤ H := by
      have := ecost_bounds e
      have := ecost_bounds f
      omega
    obtain ⟨b,q⟩ := two_pad (t := H-t) p.live (by omega)
    refine ⟨b,⟨t,by omega⟩,f,?_,ht,?_⟩
    · simpa only [hl, Nat.add_sub_of_le (by omega : t ≤ H)] using p.append q
    · simpa only [hl, q.run] using hp
  choose b t f hb using pre
  let label : F → Fin (H+1) × Bool := fun w => (t w, f w)
  have noinj : ¬ Function.Injective label := by
    intro hi
    have hh := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hh
    omega
  rw [Function.Injective] at noinj
  push Not at noinj
  obtain ⟨w,v,heq,hne⟩ := noinj
  have ht : t w = t v := congrArg Prod.fst heq
  have hf : f w = f v := congrArg Prod.snd heq
  refine ⟨b w,b v,(hb w).1,(hb v).1,?_⟩
  intro hd
  apply hne
  apply Subtype.ext
  have hw := (hF w.val w.property).1
  have hv := (hF v.val v.property).1
  apply native_injective (u := u) (b := T^[H-(t v).val] (b v)) (e := e)
    (f := f v) (t := (t v).val) (hw.trans hv.symm)
  · simpa only [ht,hf] using (hb w).2.1
  · exact (hb v).2.1
  · simpa only [ht,hf,hd,hw] using (hb w).2.2
  · simpa only [hv] using (hb v).2.2

/-- Longer segments that never revisit the designated root in the interior;
the budget is additive provided the preceding drift is nonnegative. -/
structure Stretched (u b n m L : ℕ) : Prop where
  live : UnitOdd b
  run : T^[n] b = u
  avoid : ∀ j < n, T^[j] b ≠ 1
  lower : 2^n * u ≤ 3^m * b + 2^n * L
  upper : 3^m * b ≤ 2^n * u

theorem Stretched.next {u a b s t j k L : ℕ}
    (p : Stretched u a s j L) (q : Segment a b t k)
    (hdrift : 3^j ≤ 2^s) (ha : 3^k < a) :
    Stretched u b (s+t) (j+k) (L + 3^k) := by
  refine ⟨q.live, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_add_apply, q.run, p.run]
  · intro i hi
    by_cases ht : i < t
    · intro he
      have hh := q.safe i ht
      rw [he, mul_one] at hh
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
    rw [add_comm t,Function.iterate_add_apply,q.run]
    exact p.avoid _ (by omega)
  · rw [pow_add, pow_add]
    have hm := Nat.mul_le_mul_right (2 ^ t * 3 ^ k) hdrift
    have hx := Nat.mul_le_mul_left (2 ^ t) p.lower
    have hy := Nat.mul_le_mul_left (3 ^ j)
      ((Nat.le_add_right _ _).trans q.lower)
    nlinarith only [hx,hy,hm]
  · rw [pow_add, pow_add]
    have hx := Nat.mul_le_mul_left (2 ^ t) p.upper
    have hy := Nat.mul_le_mul_left (3 ^ j) q.upper
    nlinarith only [hx,hy]

theorem Stretched.buffer {u a s j L p : ℕ} (h : Stretched u a s j L)
    (hdrift : 3^j ≤ 2^s) (hu : L + 3^p < u) : 3^p < a := by
  by_contra! ha
  have hx := Nat.mul_le_mul_left (2 ^ s) hu
  have hy := Nat.mul_le_mul hdrift ha
  have hz := Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < 2 ^ s)
  have hl := h.lower
  rw [mul_add] at hz
  omega

theorem Stretched.start {u : ℕ} (hu : UnitOdd u) : Stretched u u 0 0 0 where
  live := hu
  run := rfl
  avoid := by intros; omega
  lower := by simp
  upper := by simp

theorem Branch.repeatMany {B H : ℕ} (h : Branch B H) (hd : 3^B ≤ 2^H)
    {u : ℕ} (hu : UnitOdd u) {p : ℕ} (ht : p*3^B < u) :
    ∃ F : Finset ℕ, F.card = 2 ^ p ∧
      ∀ b ∈ F, Stretched u b (p*H) (p*B) (p*3^B) := by
  classical
  induction p with
  | zero =>
    exact ⟨{u},by simp, by simpa using Stretched.start hu⟩
  | succ p ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨F,hcard,hF⟩ := ih ((Nat.le_add_right _ _).trans_lt ht)
    have step : ∀ b : F, ∃ f : Bool → ℕ,
        Function.Injective f ∧ ∀ i, Segment b.val (f i) H B := by
      intro b
      obtain ⟨x,y,hx,hy,he⟩ := h _ (hF _ b.property).live
      refine ⟨fun i => if i then x else y,?_,?_⟩
      · rintro (_|_) (_|_) h' <;> simp [he, Ne.symm he] at h' ⊢
      · rintro (_|_) <;> simp [hx,hy]
    choose f hf using step
    let out : F × Bool → ℕ := fun a => f a.1 a.2
    have hinj : Function.Injective out := by
      rintro ⟨b,i⟩ ⟨c,j⟩ he
      change f b i = f c j at he
      have h0 := ((hf b).2 i).run
      rw [he, ((hf c).2 j).run] at h0
      have hbc : b = c := Subtype.ext h0.symm
      subst c
      exact Prod.ext rfl ((hf b).1 he)
    refine ⟨Finset.univ.image out,?_,?_⟩
    · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,
          Fintype.card_bool,Fintype.card_coe,hcard,pow_succ]
    · intro x hx
      obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
      have h1 := hF b.val b.property
      have hdrift : 3 ^ (p*B) ≤ 2 ^ (p*H) := by
        rw [Nat.mul_comm p B,Nat.mul_comm p H,pow_mul,pow_mul]
        exact Nat.pow_le_pow_left hd p
      simp only [Nat.succ_mul]
      exact h1.next ((hf b).2 i) hdrift (h1.buffer hdrift ht)

theorem Branch.fill {B H : ℕ} (h : Branch B H) (hd : 3^B ≤ 2^H)
    {u : ℕ} (hu : UnitOdd u) {p r t : ℕ} (ht : 6*r+13 ≤ t)
    (hb : p * 3^B + 3^(r+2) < u) :
    ∃ F : Finset ℕ, F.card = 2 ^ p ∧
      ∀ b ∈ F, Stretched u b (p*H+t) (p*B+(r+2)) (p*3^B+3^(r+2)) := by
  classical
  obtain ⟨F,hc,hF⟩ := h.repeatMany hd hu ((Nat.le_add_right _ _).trans_lt hb)
  have hs : ∀ b : F, ∃ c, Segment b.val c t (r+2) := fun b =>
    pad_many (hF _ b.property).live ht
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro b c he
    have hi := (hf b).run
    rw [he, (hf c).run] at hi
    exact Subtype.ext hi.symm
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe,hc]
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    have h1 := hF b.val b.property
    have h2 : 3 ^ (p*B) ≤ 2 ^ (p*H) := by
      rw [Nat.mul_comm p B,Nat.mul_comm p H,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left hd p
    exact h1.next (hf b) h2 (h1.buffer h2 hb)

theorem start_high (s : ℕ) (hs : 4 ≤ s) :
    ∃ q u : ℕ, s < q ∧ q ≤ s+6 ∧ UnitOdd u ∧ 2^q = 3*u+1 ∧ First u 1 q := by
  let q := if s % 6 < 4 then s - s%6 + 4 else s - s%6 + 8
  have hq : s < q ∧ q ≤ s+6 := by unfold q; split <;> omega
  have hc : 2^q ≡ 4 [MOD 9] ∨ 2^q ≡ 7 [MOD 9] := by
    have he : 2^(s-s%6) ≡ 1 [MOD 9] := by
      rw [show s-s%6 = 6*(s/6) by omega, pow_mul]
      simpa using (by decide : 2 ^ 6 ≡ 1 [MOD 9]).pow (s/6)
    unfold q
    split
    · right
      rw [pow_add 2 (s-s%6)]
      exact (he.mul_right (2^4)).trans (by decide)
    · left
      rw [pow_add 2 (s-s%6)]
      exact (he.mul_right (2^8)).trans (by decide)
  have hd : 2^q ≡ 1 [MOD 3] := by
    rcases hc with h|h
    · exact (h.of_dvd (by decide : 3 ∣ 9)).trans (by decide)
    · exact (h.of_dvd (by decide : 3 ∣ 9)).trans (by decide)
  have hh : 16 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ q by omega)
  obtain ⟨u,he⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ 2^q)).mp hd.symm
  have hu : ¬3 ∣ u := by
    unfold Nat.ModEq at hc
    omega
  have pq := stepSegment (u := 1) (a := q) (by omega) (by rw [mul_one,he,add_comm]) hu
  refine ⟨q,u,hq.1,hq.2,pq.live,he.trans (add_comm _ _),pq.run,?_⟩
  intro i hi
  cases i with
  | zero => simp; omega
  | succ i =>
    have hh' : T u = 2 ^ (q-1)*1 := by
      have hd' : q = (q-1)+1 := by omega
      have ht := congrArg (fun k => (2:ℕ)^k) hd'
      simp only [pow_succ'] at ht
      have hu0 := pq.live.odd
      obtain ⟨a,ha⟩ := hu0
      unfold T
      split <;> omega
    rw [Function.iterate_succ_apply, hh']
    have hu' : T^[i] (2 ^ (q-1)*1) = 2 ^ (q-1-i) * 1 := by
      simpa [Nat.add_sub_of_le (by omega : i ≤ q-1)] using even_run 1 i (q-1-i)
    rw [hu',mul_one]
    have hgt : 1 < 2 ^ (q-1-i) := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < q-1-i)
    omega

end Extreme
