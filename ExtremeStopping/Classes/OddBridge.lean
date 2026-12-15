import ExtremeStopping.Classes.RefinePower
import ExtremeStopping.Classes.RouteControl

/-! A synchronized bridge for every odd modulus, including powers of three. -/

namespace Extreme.Classes

/-- At one fixed time every unit is reached from every specified residue class. -/
def Bridge (m : ℤ) (k : ℕ) : Prop :=
  ∀ c : ℤ, ∃ d : ℕ, ∀ y : ℤ, ¬ 3 ∣ y → ∃ x b : ℤ,
    x ≡ c [ZMOD m] ∧ Route k d b ∧ 2^k*y = 3^d*x+b

private lemma choose_power {h q r s : ℕ} {b u : ℤ} (hh : 0 < h) (hr : h ≤ r)
    (h₂ : (2:ℤ)^h ≡ 1 [ZMOD q]) (h₃ : Nat.Coprime 3 q)
    (hu : ¬3 ∣ u) :
    ∃ a : ℤ, ∀ w : ℤ, w ≡ a [ZMOD q] → w ≡ b [ZMOD 3^h] →
      ∃ j : ℕ, 0 < j ∧ j ≤ 4 * 3^(h+1)+2*(3^r*h) ∧
        (2:ℤ)^(s+j) ≡ u-9*w [ZMOD 3^(r+1)*q] := by
  have hy : ¬3 ∣ u-9*b := by omega
  obtain ⟨e,he,he',heq⟩ := two_lift_shift h s _ hy
  have hco : IsCoprime (3:ℤ) q := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact h₃
  obtain ⟨a,ha⟩ := solve_linear (show IsCoprime (9:ℤ) q from
    (show (9:ℤ) = 3^2 by decide) ▸ hco.pow_left) (u-2^(s+e))
  refine ⟨a,?_⟩
  intro w hw hw'
  have h0 : (2:ℤ)^(s+e) ≡ u-9*w [ZMOD 3^(h+1)] := by
    apply (heq.of_dvd (pow_dvd_pow (3:ℤ) (by omega))).trans
    have hl : (9:ℤ)*b ≡ 9*w [ZMOD 3^(h+1)] := by
      have hf : (9:ℤ)*b ≡ 9*w [ZMOD 9*3^h] := hw'.symm.mul_left'
      apply hf.of_dvd
      rw [pow_succ']
      exact mul_dvd_mul_right (by decide : (3:ℤ) ∣ 9) _
    exact Int.ModEq.rfl.sub hl
  obtain ⟨k,hk,hkh,hk'⟩ := refine_power hh hr h0
  refine ⟨e+2*k,by omega,by omega,?_⟩
  rw [← Nat.add_assoc s e]
  rw [← Int.modEq_and_modEq_iff_modEq_mul]
  · refine ⟨hk',?_⟩
    have h4 : (2:ℤ)^(2*k) ≡ 1 [ZMOD q] := by
      obtain ⟨t,ht⟩ := hkh
      rw [ht,mul_left_comm,pow_mul]
      simpa only [one_pow] using h₂.pow (2*t)
    rw [pow_add (2:ℤ) (s+e)]
    have hw0 := (hw.mul_left 9).trans ha
    convert ((h4.mul_left ((2:ℤ)^(s+e))).trans
      (show (2:ℤ)^(s+e)*1 ≡ u-9*w [ZMOD q] from ?_)) using 1
    convert (Int.ModEq.rfl (a:=u)).sub hw0.symm using 1
    ring
  · simpa using h₃.pow_left (r+1)

/-- The chosen time depends only on the modulus, not on the residue or root. -/
theorem odd_bridge {q : ℕ} (hq : 0 < q) (h₂ : Nat.Coprime 2 q) (h₃ : Nat.Coprime 3 q)
    (l : ℕ) : ∃ n : ℕ, Bridge (3^l*q) n := by
  obtain ⟨h,hh,h2,h3⟩ := common_period hq h₂ h₃
  obtain ⟨s,d,hd,b,hw⟩ := route_control hq hh h2 h3
  let r := d+1+l
  let K := 4 * 3^(h+1)+2*(3^r*h)+1
  refine ⟨s+K,?_⟩
  intro c
  refine ⟨d+2,?_⟩
  intro y hy
  let u : ℤ := 2^(s+K)*y-3^(d+2)*c-2^s*3
  have hu : ¬3 ∣ u := by
    have he := pow_two_unit hy (s+K)
    unfold u
    rw [pow_succ' (3:ℤ) (d+1),mul_assoc]
    omega
  obtain ⟨a,ha⟩ := choose_power (s:=s) (r:=r) (b:=b) (by omega) (by unfold r; omega)
    h2 h₃ hu
  obtain ⟨w,p,hwa,hwb⟩ := hw a
  obtain ⟨j,hj,hK,he⟩ := ha w hwa hwb
  apply (p.then_do (two_gaps hj (by unfold K; omega : j < K))).reach
  have hm : (3:ℤ)^(d+2)*(3^l*q) = 3^(r+1)*q := by
    rw [← mul_assoc,← pow_add,show d+2+l = r+1 by unfold r; omega]
  rw [hm]
  rw [Int.modEq_iff_dvd]
  obtain ⟨z,hz⟩ := he.dvd
  unfold u at hz
  rw [pow_add (2:ℤ) s j] at hz
  exact ⟨-z,by linear_combination -hz⟩

end Extreme.Classes
