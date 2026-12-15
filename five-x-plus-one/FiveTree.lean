import FiveTree.Tree.Many
import FiveTree.Tree.Few
import FiveTree.Tree.Transfer
import Mathlib.Data.Set.Card

/-!
# The full integer 5x+1 preimage tree

Uniform exponential growth at exact depth n for every root not
divisible by five. This concerns preimages, not forward divergence.
-/

namespace Five
open Real Filter
open scoped Topology

theorem lower {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    ∀ z : ℤ, ¬ 5 ∣ z → exp ((target-e)*n) ≤ (leaves z n).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (many (show 6*target-3*e < 6*target by linarith only [he]))
  obtain ⟨j,hj⟩ := exists_nat_gt (9*target/(3*e))
  filter_upwards [eventually_ge_atTop (6*(N+j)+4)] with n hn
  intro z hz
  let l := (n-4)/6
  have hl : N ≤ l := by unfold l; omega
  have hjl : j ≤ l := by unfold l; omega
  have hh : 9*target ≤ (l:ℝ)*(3*e) :=
    (div_le_iff₀ (by positivity)).mp (hj.le.trans (by exact_mod_cast hjl))
  refine le_trans ?_ (hN l hl n (by unfold l; omega) z hz)
  have hi : (n:ℝ) ≤ 6*l+9 := by exact_mod_cast (show n ≤ 6*l+9 by unfold l; omega)
  have lo : (6:ℝ)*l ≤ n := by exact_mod_cast (show 6*l ≤ n by unfold l; omega)
  exact exp_le_exp.mpr (by linarith only [hh,mul_le_mul_of_nonneg_left hi target_pos.le,
    mul_le_mul_of_nonneg_left lo he.le])

/-- The same threshold N works for all positive or negative unit roots.
Every preimage is counted, even when the forward path already visited the root. -/
theorem uniform_fibres :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℤ, ¬ 5 ∣ z →
      ∃ s : Finset ℤ,
        (∀ x : ℤ, x ∈ s ↔ (fun y : ℤ => if y % 2 = 0 then y/2 else (5*y+1)/2)^[n] x = z) ∧
        exp ((log (6/5)-ε)*n) ≤ s.card ∧ (s.card:ℝ) ≤ exp ((log (6/5)+ε)*n) := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((lower hε).and (upper hε))
  exact ⟨N,fun n hn z hz =>
    ⟨leaves z n,fun _ => mem_leaves,(hN n hn).1 z hz,(hN n hn).2 z⟩⟩

/-- Limit form for arbitrary sequences of eligible integer roots. -/
theorem growth_limit (z : ℕ → ℤ) (hz : ∀ n, ¬ 5 ∣ z n) :
    Tendsto (fun n : ℕ =>
      log (({x : ℤ | (fun y : ℤ => if y % 2 = 0 then y/2 else (5*y+1)/2)^[n] x =
        z n}.ncard : ℕ) : ℝ) / n) atTop (𝓝 (log (6/5))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_fibres (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨s,hs,hl,hu⟩ := hN n hn (z n) (hz n)
  have hset : {x : ℤ | (fun y : ℤ => if y % 2 = 0 then y/2 else (5*y+1)/2)^[n] x = z n}
      = (s : Set ℤ) := Set.ext fun x => (hs x).symm
  have hp : (0:ℝ) < s.card := (exp_pos _).trans_le hl
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  have hlo := (le_div_iff₀ hpos).mpr ((le_log_iff_exp_le hp).mpr hl)
  have hhi := (div_le_iff₀ hpos).mpr ((log_le_iff_le_exp hp).mpr hu)
  rw [hset,Set.ncard_coe_finset,Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,hε]

/-- Every specified residue occurs at the same exponential rate among exact
first hits. The modulus is fixed, but neither the class nor the root is fixed. -/
theorem uniform_progression {q : ℕ} (hq : 0 < q) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℤ, ¬ 5 ∣ z → ∀ c : ℤ,
      ∃ s : Finset ℤ,
        (∀ x : ℤ, x ∈ s ↔ T^[n] x = z ∧ x ≡ c [ZMOD q] ∧ ∀ j < n, T^[j] x ≠ z) ∧
        exp ((log (6/5)-ε)*n) ≤ s.card ∧ (s.card:ℝ) ≤ exp ((log (6/5)+ε)*n) := by
  intro ε hε
  obtain ⟨k,h⟩ := fixed_bridge hq
  have hlo := transfer_lower (fun _ => lower)
    (fun z n c => (firstResidue z n q c).card) k (fun _ hz => h.bound hz) hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlo.and (upper hε))
  refine ⟨N,?_⟩
  intro n hn z hz c
  obtain ⟨hl,hu⟩ := hN n hn
  refine ⟨firstResidue z n q c,fun _ => mem_firstResidue,hl z hz c,le_trans ?_ (hu z)⟩
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- Pruning multiples of five, and even imposing the additional first-hit
condition, both preserve the uniform growth rate. -/
theorem uniform_pruned :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℤ, ¬ 5 ∣ z →
      ∃ f u : Finset ℤ,
        (∀ x : ℤ, x ∈ f ↔ T^[n] x = z ∧ ¬5 ∣ x ∧ ∀ j < n, T^[j] x ≠ z) ∧
        (∀ x : ℤ, x ∈ u ↔ T^[n] x = z ∧ ¬5 ∣ x) ∧
        exp ((log (6/5)-ε)*n) ≤ f.card ∧ f ⊆ u ∧
        (u.card:ℝ) ≤ exp ((log (6/5)+ε)*n) := by
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_progression (q:=5) (by decide) ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (upper hε)
  refine ⟨N+M,?_⟩
  intro n hn z hz
  obtain ⟨s,hs,hl,_⟩ := hN n (by omega) z hz 1
  refine ⟨firstAt z n,unitsAt z n,fun _ => mem_firstAt,fun _ => mem_unitsAt,
    hl.trans (Nat.cast_le.mpr (Finset.card_le_card ?_)),Finset.filter_subset _ _,
    le_trans ?_ (hM n (by omega) z)⟩
  · intro x hx
    obtain ⟨hx,he,hf⟩ := (hs x).mp hx
    exact mem_firstAt.mpr ⟨hx, fun h => (by decide : ¬(5:ℤ) ∣ 1) (he.dvd_iff.mp h),hf⟩
  · exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- The complementary roots have a single explicit preimage at every depth. -/
theorem nonunit_preimages {z : ℤ} (hz : 5 ∣ z) (n : ℕ) (x : ℤ) :
    T^[n] x = z ↔ x = 2^n*z := by
  rw [← mem_leaves,divisible_fibre hz,Finset.mem_singleton]

/-- Limit form with both the class and the root free to vary with the depth. -/
theorem progression_limit {q : ℕ} (hq : 0 < q) (z c : ℕ → ℤ) (hz : ∀ n, ¬ 5 ∣ z n) :
    Tendsto (fun n : ℕ =>
      log (({x : ℤ | T^[n] x = z n ∧ x ≡ c n [ZMOD q] ∧
        ∀ j < n, T^[j] x ≠ z n}.ncard : ℕ) : ℝ) / n) atTop (𝓝 (log (6/5))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := uniform_progression hq (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨s,hs,hl,hu⟩ := hN n hn (z n) (hz n) (c n)
  have hset : {x : ℤ | T^[n] x = z n ∧ x ≡ c n [ZMOD q] ∧
      ∀ j < n, T^[j] x ≠ z n} = (s : Set ℤ) := Set.ext fun x => (hs x).symm
  have hp : (0:ℝ) < s.card := (exp_pos _).trans_le hl
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  have hlo := (le_div_iff₀ hpos).mpr ((le_log_iff_exp_le hp).mpr hl)
  have hhi := (div_le_iff₀ hpos).mpr ((log_le_iff_le_exp hp).mpr hu)
  rw [hset,Set.ncard_coe_finset,Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,hε]

end Five

#print axioms Five.Tilt.flat
#print axioms Five.lower_words
#print axioms Five.uniform_fibres
#print axioms Five.growth_limit
#print axioms Five.fixed_bridge
#print axioms Five.uniform_progression
#print axioms Five.uniform_pruned
#print axioms Five.nonunit_preimages
#print axioms Five.progression_limit
