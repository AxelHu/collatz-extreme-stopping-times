import ExtremeStopping.Entropy.Advantage

/-!
# A common formalism for upper densities and trimmed prices

A price may have many deterministic tables. It is a function of the low
trits alone. It only needs a one-sided increment bound: lost mass at the
next digit can make a logarithmic score drop arbitrarily sharply. The
upper envelope is a limsup; a subadditive limit is not required.
-/

namespace Extreme
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section

structure Price (τ : Type) where
  score : τ → ℕ → ℕ → ℝ
  allowed : ℕ → Prop
  C : ℝ
  pos : 0 < C
  base : ∀ t x, score t 0 x = 0
  congr : ∀ t n {x y : ℕ}, x ≡ y [MOD 3^n] → score t n x = score t n y
  step : ∀ t n x, score t (n+1) x ≤ score t n x + C

namespace Price
variable {τ : Type} (P : Price τ)

theorem steps {i j : ℕ} (h : i ≤ j) (t : τ) (x : ℕ) :
    P.score t j x ≤ P.score t i x + P.C*((j:ℝ)-i) := by
  induction h with
  | refl => simp
  | @step j _ ih =>
    rw [Nat.cast_succ]
    linarith only [ih,P.step t j x]

theorem bound (t : τ) (n x : ℕ) : P.score t n x ≤ P.C*n := by
  simpa only [P.base,zero_add,Nat.cast_zero,sub_zero] using P.steps (Nat.zero_le n) t x

/-- The trit to trit increment used on a grid, clipped only from below. -/
def gain (D : ℕ) (t : τ) (i x : ℕ) (z : Block D) : ℝ :=
  max 0 (P.score t (i+D) (x%3^i + 3^i*z.val) - P.score t i x)

theorem gain_sup (D : ℕ) (t : τ) (i x : ℕ) (z : Block D) :
    P.gain D t i x z ≤ P.C*D := by
  have hp := P.pos
  have hc : x%3^i + 3^i*z.val ≡ x [MOD 3^i] := by simp [Nat.ModEq]
  refine max_le (by positivity) ?_
  have h := P.steps (Nat.le_add_right i D) t (x%3^i+3^i*z.val)
  rw [P.congr t i hc, Nat.cast_add] at h
  linarith only [h]

theorem gain_window {n D : ℕ} (t : τ) (i : ℕ) (z : Block n) (y : ℕ)
    (hy : y ≡ z.val [MOD 3^i]) :
    P.score t (i+D) z.val - P.score t i z.val ≤ P.gain D t i y (window D i z) := by
  have e : (y%3^i + 3^i*(window D i z).val) ≡ z.val [MOD 3^(i+D)] := by
    rw [window,ZMod.val_natCast,show y%3^i=z.val%3^i from hy,pow_add]
    rw [← Nat.mod_mul]
    exact Nat.mod_modEq _ _
  rw [gain,P.congr _ _ e,P.congr _ _ hy]
  exact le_max_right _ _

def cofinal (a : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, P.allowed n ∧ ∃ t x, a*n ≤ P.score t n x

def Envelope (a : ℝ) : Prop :=
  (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, P.allowed n → ∀ t x, P.score t n x ≤ (a+e)*n) ∧
    ∀ e : ℝ, 0 < e → P.cofinal (a-e)

theorem envelope_of_cofinal {b : ℝ} (hb : P.cofinal b) :
    ∃ a : ℝ, b ≤ a ∧ P.Envelope a := by
  let S : Set ℝ := {r | P.cofinal r}
  have hi (r : ℝ) (hr : r ∈ S) : r ≤ P.C := by
    obtain ⟨n,hn,_,t,x,h⟩ := hr 1
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    exact (mul_le_mul_iff_left₀ hp).mp (h.trans (P.bound t n x))
  have bd : BddAbove S := ⟨P.C,hi⟩
  refine ⟨sSup S,le_csSup bd hb,?_,?_⟩
  · intro e he
    have h : ¬ P.cofinal (sSup S+e) :=
      fun ha => (lt_add_of_pos_right _ he).not_ge (le_csSup bd ha)
    unfold cofinal at h
    push Not at h
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun n hn h t x => (hN n hn h t x).le⟩
  · intro e he N
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨b,hb⟩)
      (sub_lt_self (sSup S) he)
    obtain ⟨n,hn,h,t,x,hx⟩ := hr N
    exact ⟨n,hn,h,t,x,(mul_le_mul_of_nonneg_right hr'.le (Nat.cast_nonneg n)).trans hx⟩

def Near (a e : ℝ) (n : ℕ) (μ : Block n → ℝ) : Prop :=
  Prob μ ∧ P.allowed n ∧ ∃ t, ∀ x, 0 < μ x → (a-e)*n ≤ P.score t n x.val

theorem near_rate {a : ℝ} (ha : P.Envelope a) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ log 3 ∧
      (∀ ξ : ℝ, 0 < ξ → ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, ∀ {n : ℕ} {μ : Block n → ℝ},
        N ≤ n → P.Near a e n μ → entropy μ ≤ (R+ξ)*n) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ n ≥ N, ∃ μ,
        P.Near a e n μ ∧ (R-ξ)*n ≤ entropy μ) := by
  have many : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ μ, P.Near a ε n μ := by
    intro ε hε N
    obtain ⟨n,hn,hv,t,x,hx⟩ := ha.2 ε hε N
    let μ : Block n → ℝ := fun y => if y = x then 1 else 0
    have hμ : Prob μ := by
      unfold Prob μ
      exact ⟨fun y => by split <;> simp, by simp⟩
    refine ⟨n,hn,μ,hμ,hv,t,?_⟩
    intro y hy
    have he : y = x := by by_contra h; simp [μ,h] at hy
    rw [he,ZMod.val_natCast,P.congr _ _ (Nat.mod_modEq _ _)]
    exact hx
  have mono : ∀ {e e' n μ}, 0 < e → e ≤ e' → P.Near a e n μ → P.Near a e' n μ := by
    rintro e e' n μ _ he ⟨hμ,hv,t,h⟩
    exact ⟨hμ,hv,t,fun x hx => (mul_le_mul_of_nonneg_right (sub_le_sub_left he a)
      (Nat.cast_nonneg n)).trans (h _ hx)⟩
  obtain ⟨R,hR,hR',hi,lo⟩ := entropy_rate (P.Near a) (fun _ h => h.1) mono many
  refine ⟨R,hR,hR',?_,lo⟩
  intro ξ hξ
  obtain ⟨e,he,N,h⟩ := hi ξ hξ
  exact ⟨e,he,N,fun hn hn' => h he le_rfl hn hn'⟩

/-- A fixed mean deficit for arbitrarily accurate control of the upper tail. -/
def Saving (a : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∀ e : ℝ, 0 < e → ∃ D : ℕ, 1 ≤ D ∧ ∀ t i x,
    (∀ z, P.gain D t i x z ≤ (a+e)*D) ∧
    ∑ z, P.gain D t i x z ≤ Fintype.card (Block D) * ((a-g)*D)

/-- A prescribed low target and one short code determine the whole shift
set. A near-extreme complete target has a large subfamily of shifts giving
near-extreme high targets. The code may depend on the complete target. -/
structure Slice (a e ξ k : ℝ) (t : τ) (l n : ℕ) where
  low : P.allowed l
  high : P.allowed n
  p : τ
  q : τ
  b : ℕ
  small : log (b+1:ℝ) ≤ e*n
  v : Fin (b+1) → Block n → Block n
  inj : ∀ c, Function.Injective (v c)
  J : Block l × Fin (b+1) → Finset (Block n)
  shifts : ∀ (x : Block l) (y : Block n),
    (a-ξ)*(l+n:ℝ) ≤ P.score t (l+n) (x.val + 3^l*y.val) →
    (a-e)*l ≤ P.score p l x.val ∧
      ∃ c : Fin (b+1), ∃ K : Finset (Block n), K.Nonempty ∧ K ⊆ J (x,c) ∧
        k*n ≤ log K.card ∧ log (J (x,c)).card ≤ log K.card + e*n ∧
          ∀ u ∈ K, (a-e)*n ≤ P.score q n (u + v c y).val

def Expansion (a : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ∃ M : ℕ,
    ∀ m ≥ M, P.allowed m → ∀ t : τ, ∃ l n : ℕ, m = l+n ∧ N ≤ l ∧ l ≤ n ∧
      Nonempty (P.Slice a e ξ k t l n)

end Price
end
end Extreme
