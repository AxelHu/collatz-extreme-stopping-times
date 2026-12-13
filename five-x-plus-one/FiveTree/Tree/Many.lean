import FiveTree.Tree.Root
import FiveTree.Tree.Verify
import FiveTree.Quota.Lower

/-!
# Distinct genuine preimages from a common auxiliary quota

Padding may differ between words. The valuation fixes the padding
because each unpadded endpoint is odd, even for negative targets.
-/

namespace Five
open Real Filter Finset

variable {n l : ℕ} {z : ℤ} {e : Fin 4} {w : Word}

theorem pad_eq {u v : ℤ} {r s : ℕ} (hu : u%2 ≠ 0) (hv : v%2 ≠ 0)
    (h : 2^r*u = 2^s*v) : r = s ∧ u = v := by
  have aux {a b : ℤ} {i j : ℕ} (ha : a%2 ≠ 0) (he : 2^i*a = 2^j*b) : j ≤ i := by
    by_contra! hlt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hlt)
    rw [hd,add_assoc,pow_add (2:ℤ) i,mul_assoc] at he
    have hh := mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) he
    rw [pow_add,pow_one] at hh
    exact ha (by rw [hh,mul_assoc]; omega)
  have he := le_antisymm (aux hv h.symm) (aux hu h)
  subst s
  exact ⟨rfl,mul_left_cancel₀ (by positivity) h⟩

def tip (z : ℤ) (e : Fin 4) (w : Word) : ℤ :=
  decode (clk w+(1+e.val)) z 0 w 0

theorem tip_path (hz : Key z e) (hw : Legal w (digits z e w.length)) :
    Path (clk w+(1+e.val)) z (tip z e w) e 0 w 0 := by
  obtain ⟨y,h⟩ := make_path hz hw
  rw [tip,h.decode_eq]
  exact h

def atDay (n : ℕ) (z : ℤ) (e : Fin 4) (w : Word) :=
  2^(n-(clk w+(1+e.val)))*tip z e w

theorem lower_lot (hz : Key z e) (ht : 6*l+4 ≤ n) {A : Lot}
    (ha : ∀ w ∈ A, w.length = l ∧ clk w ≤ 6*l ∧ Legal w (digits z e l)) :
    A.card ≤ (leaves z n).card := by
  have hp (v : Word) (hv : v ∈ A) :
      Path (clk v+(1+e.val)) z (tip z e v) e 0 v 0 := by
    exact tip_path hz (by rw [(ha v hv).1]; exact (ha v hv).2.2)
  have hm : A.image (atDay n z e) ⊆ leaves z n := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [mem_leaves,atDay]
    have hc := (ha v hv).2.1
    have he : n = (clk v+(1+e.val)) + (n-(clk v+(1+e.val))) := by omega
    conv_lhs => lhs; rw [he]
    rw [Function.iterate_add_apply,T_pad]
    exact (hp v hv).realize
  have hinj : Set.InjOn (atDay n z e) (A : Set Word) := by
    intro v hv w hw he
    have h₁ := hp v hv
    have h₂ := hp w hw
    obtain ⟨heq,hval⟩ := pad_eq (h₁.parity.mpr rfl) (h₂.parity.mpr rfl) he
    obtain ⟨hl₁,hc₁,_⟩ := ha v hv
    obtain ⟨hl₂,hc₂,_⟩ := ha w hw
    have hl := hl₁.trans hl₂.symm
    have hc : clk v = clk w := by omega
    apply bias_injective hl hc
    have hj := h₁.2
    rw [hc,hval,hl,h₂.2] at hj
    simp only [rest,mul_zero,pow_zero,one_mul,hl] at hj
    omega
  exact (card_image_of_injOn hinj).symm.le.trans (card_le_card hm)

theorem many {r : ℝ} (hr : r < 6*target) : ∀ᶠ l : ℕ in atTop,
    ∀ n : ℕ, 6*l+4 ≤ n → ∀ z : ℤ, ¬ 5 ∣ z → exp (r*l) ≤ (leaves z n).card := by
  filter_upwards [lower_words hr] with l hl
  intro n hn z hz
  obtain ⟨e,he⟩ := has_key hz
  obtain ⟨A,hA,ha⟩ := hl (digits z e l)
  exact hA.trans (by exact_mod_cast lower_lot he hn ha)

end Five
