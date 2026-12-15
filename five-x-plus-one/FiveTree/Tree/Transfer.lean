import FiveTree.Tree.Bridge
import FiveTree.Tree.Few

/-! Polynomial losses and a fixed clock shift preserve the uniform lower exponent. -/

namespace Five
open Finset
open scoped Classical
noncomputable section

open Real Filter
open scoped Topology

private theorem polynomial_transfer {n k r u : ℕ} {δ ε : ℝ}
    (ht : 2*δ ≤ target) (he : 3*δ ≤ ε) (he' : 0 < ε)
    (hk : k ≤ n) (hc : target*k ≤ δ*n)
    (hp : 4*((n:ℝ)+1)^3+1 ≤ exp (δ*n))
    (hlo : exp ((target-δ)*n) ≤ (r:ℝ))
    (hh : r ≤ (n+1)^2*(u+n+k+1)) :
    exp ((target-ε)*((n:ℝ)+k)) ≤ u := by
  by_contra! hb
  let E := exp ((target-2*δ)*n)
  have hE : (1:ℝ) ≤ E := one_le_exp_iff.mpr (mul_nonneg (by linarith only [ht]) (by positivity))
  have h1 : (u:ℝ) < E := hb.trans_le (exp_le_exp.mpr (by
    linarith only [hc,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)),
      mul_nonneg he'.le (by positivity : 0 ≤ (k:ℝ))]))
  have h2 : (r:ℝ) ≤ ((n:ℝ)+1)^2*(u+n+k+1) := by exact_mod_cast hh
  have h3 : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h4 : (u:ℝ)+n+k+1 < 4*((n:ℝ)+1)*E := by
    linarith only [h1,h3,hE,mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (n:ℝ)),
      show (0:ℝ) ≤ n by positivity]
  apply lt_irrefl (r:ℝ)
  calc
    _ ≤ _ := h2
    _ < ((n:ℝ)+1)^2*(4*((n:ℝ)+1)*E) := mul_lt_mul_of_pos_left h4 (by positivity)
    _ ≤ (4*((n:ℝ)+1)^3+1)*E := by linarith only [hE]
    _ ≤ exp (δ*n)*E := mul_le_mul_of_nonneg_right hp (by unfold E; positivity)
    _ = exp ((target-δ)*n) := by unfold E; rw [← exp_add]; congr 1; ring
    _ ≤ _ := hlo

/-- A common shift and polynomial loss still allow variation of both the root
and the extra label after the depth threshold has been chosen. -/
theorem transfer_lower
    (lo : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, ¬5 ∣ z →
      exp ((target-δ)*n) ≤ (leaves z n).card)
    (F : ℤ → ℕ → ℤ → ℕ) (k : ℕ)
    (bound : ∀ (z : ℤ), ¬ 5 ∣ z → ∀ (c : ℤ) (n : ℕ),
      (leaves z n).card ≤ (n+1)^2*(F z (n+k) c+n+k+1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, ¬ 5 ∣ z → ∀ c : ℤ, exp ((target-ε)*n) ≤ F z n c := by
  let δ := min (target/2) (ε/3)
  have ht := target_pos
  have hd : 0 < δ := by unfold δ; positivity
  have ht' : 2*δ ≤ target := by linarith only [show δ ≤ target/2 from min_le_left _ _]
  have he' : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨M,hM⟩ := exists_nat_gt (target*k/δ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((polynomial hd).and (lo δ hd))
  filter_upwards [eventually_ge_atTop (N+M+k+k)] with m hm
  intro z hz c
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+k := ⟨m-k,by omega⟩
  have hc : target*k ≤ δ*n := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (hM.le.trans (by exact_mod_cast (show M ≤ n by omega)))
  obtain ⟨hp,hlo⟩ := hN n (by omega)
  rw [Nat.cast_add]
  exact polynomial_transfer ht' he' he (by omega) hc hp (hlo z hz) (bound z hz c n)

end
end Five
