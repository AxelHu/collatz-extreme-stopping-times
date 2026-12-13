import FiveTree.Tree.Path

/-!
# Sufficiency of the path identity
-/

namespace Five

variable {n k r : ℕ} {z y : ℤ} {e : Fin 4} {w : Word}

theorem rest_odd (k : ℕ) (w : Word) : rest k w ≡ 1 [ZMOD 2] := by
  have hd : (2:ℤ) ∣ bias w := by exact_mod_cast bias_even w
  have hm := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd ((2:ℤ)^(4*k)))
  simpa only [rest,zero_add] using hm.add (parity_pow w.length)

theorem Path.parity (h : Path n z y e k w r) : (y%2 ≠ 0) ↔ r=0 := by
  have htwo : (2:ℤ) ∣ 2^n*z :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (show n ≠ 0 by rw [h.1]; unfold days; omega)) z
  rw [h.2] at htwo
  have hz := Int.modEq_zero_iff_dvd.mpr htwo
  have hs := ((parity_pow (w.length+1)).mul_right y).add ((rest_odd k w).mul_left (2^r))
  rw [one_mul,mul_one] at hs
  have hh := hs.symm.trans hz
  rw [Int.modEq_zero_iff_dvd] at hh
  cases r with
  | zero => rw [pow_zero] at hh; omega
  | succ r => rw [pow_succ'] at hh; omega

theorem Path.realize (h : Path n z y e k w r) : T^[n] y = z := by
  induction n generalizing y k w r with
  | zero => have he := h.1; unfold days at he; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | succ r =>
      have he : y%2 = 0 := by by_contra hn; have := h.parity.mp hn; omega
      exact ih ((path_double (T_even he)).mp h)
    | zero =>
      have ho := T_odd (h.parity.mpr rfl)
      induction w using List.reverseRecOn with
      | nil =>
        have hd := h.1
        simp only [days,clk_nil] at hd
        rw [(path_first ho (by omega : n = 4*k+e.val)).mp h,T_pad]
      | append_singleton w a _ => exact ih ((path_advance ho a).mp h)

end Five
