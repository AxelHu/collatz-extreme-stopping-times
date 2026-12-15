import ExtremeStopping.Quota.Expand
import ExtremeStopping.Intervals.Bounds
import ExtremeStopping.Classes.Main

/-!
# A lower bound for the extremal total stopping time

For the shortcut map, let u>1 solve u log u − (u−1) log(u−1) = log 3.
Below u/(u log 2 − log 3), every sufficiently large fixed-ratio
multiplicative interval contains polynomially many odd, ternary-unit
starts with finite first hitting time larger than the prescribed
multiple of their natural logarithm. No assumption on termination
of other orbits is used.
-/

namespace Extreme
open Real Filter

theorem uniform_means :
    ∀ s d : ℕ, 2 ≤ d → d ≤ s → 3^d < (s-2).choose (d-2) →
      ∀ u : ℝ, (s : ℝ) < u*d → ∃ C B : ℕ, 11 ≤ C ∧ 0 < B ∧
        ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, meanPrice C B n x ≤ u*n := by
  intro s d hd hs hcard u hu
  obtain ⟨C,B,hC,hB,typ⟩ := Book.typical_menu hd hs hcard
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨w,hw,hwu⟩ := exists_between ((div_lt_iff₀ hd').mpr hu)
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) (hw.trans hwu)
  let P := trimmed hC hB
  have hno : ¬ P.cofinal u := by
    intro hc
    obtain ⟨a,hua,env⟩ := P.envelope_of_cofinal hc
    have ha := hu0.trans_le hua
    exact P.squeeze ha env
      (trimmed_saving hC hB (hwu.trans_le hua) (typ w ((div_lt_iff₀ hd').mp hw)) env)
      (trimmed_expansion hC hB ha env)
  unfold Price.cofinal at hno
  push Not at hno
  obtain ⟨N,hN⟩ := hno
  exact ⟨C,B,hC,hB,eventually_atTop.mpr ⟨N,fun n hn x => (hN n hn trivial () x).le⟩⟩

theorem uniform_menu : UniformMenuTheorem := uniform_menu_of_means uniform_means

theorem every_interval_slow {u : ℝ} (hu : 1 < u) (he : G u = log 3) :
    ∀ c : ℝ, c < u/(u * log 2 - log 3) →
      ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ,
        X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
          Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ, First b 1 n ∧ c * log (b : ℝ) < (n : ℝ) :=
  slow_of_menu uniform_menu hu he

/-- Self-contained statement with no project-specific definitions. -/
theorem extremal_lower_bound :
    ∃ u : ℝ, 1 < u ∧ u*log u - (u-1)*log (u-1) = log 3 ∧
      (∀ v : ℝ, 1 < v → v*log v - (v-1)*log (v-1) = log 3 → v = u) ∧
      0 < u*log 2 - log 3 ∧
      41.67764765 < u/(u*log 2-log 3) ∧ u/(u*log 2-log 3) < 41.67764766 ∧
      ∀ c : ℝ, c < u/(u * log 2 - log 3) →
        ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ t : Finset ℕ,
          X^α ≤ (t.card : ℝ) ∧ ∀ b ∈ t, X ≤ (b : ℝ) ∧ (b : ℝ) < A*X ∧
            Odd b ∧ ¬ 3 ∣ b ∧ ∃ n : ℕ,
              (let step := fun m : ℕ => if m % 2 = 0 then m/2 else (3*m+1)/2
               step^[n] b = 1 ∧ ∀ j < n, step^[j] b ≠ 1) ∧ c * log (b : ℝ) < (n : ℝ) := by
  obtain ⟨u,⟨hu,he⟩,huniq⟩ := existsUnique_critical
  obtain ⟨hl,hh⟩ := coefficient_bounds hu he
  refine ⟨u,hu,he,fun v hv h => huniq v ⟨hv,h⟩,sub_pos.mpr (critical_drift hu he),hl,hh,?_⟩
  intro c hc
  obtain ⟨α,hα,h⟩ := every_interval_slow hu he c hc
  exact ⟨α,hα,fun A hA => eventually_atTop.1 (h A hA)⟩

/-- Every requested time in a compact subinterval of the open slope range is
within bounded distance of a single exact first-hit clock shared by all
starting classes. Even the residue class of this clock can be prescribed. -/
theorem shared_clocks {u : ℝ}
    (hu : 1 < u) (he : u*log u-(u-1)*log (u-1) = log 3)
    {r R : ℝ} (hr : 1/log 2 < r) (hR : R < u/(u*log 2-log 3)) :
    ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ h : ℕ, 0 < h → ∃ L : ℝ, 0 < L ∧
      ∀ q : ℕ, 0 < q → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      ∀ y : ℝ, r*log X ≤ y → y ≤ R*log X → ∀ e : ℕ, ∃ n : ℕ,
      |(n:ℝ)-y| ≤ L ∧ n ≡ e [MOD h] ∧ ∀ c : ℕ,
      ∃ t : Finset ℕ, X^α ≤ (t.card:ℝ) ∧ ∀ b ∈ t,
        X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ c [MOD q] ∧
        (let step := fun m : ℕ => if m % 2 = 0 then m/2 else (3*m+1)/2
         step^[n] b = 1 ∧ ∀ j < n, step^[j] b ≠ 1) := by
  obtain ⟨α,hα,hs⟩ := Classes.band uniform_menu hu he hr hR
  refine ⟨α,hα,?_⟩
  intro A hA h hh
  obtain ⟨L,hL,hl⟩ := hs A hA h hh
  refine ⟨L,hL,?_⟩
  intro q hq
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp (hl q hq)
  exact ⟨max X₀ 1,le_max_right _ _,fun X hx => hX X ((le_max_left _ _).trans hx)⟩

/-- The extremal lower bound in every starting class, with simultaneous
first hits at a common time in any prescribed time class. -/
theorem every_class_slow {u c : ℝ}
    (hu : 1 < u) (he : u*log u-(u-1)*log (u-1) = log 3)
    (hc : c < u/(u*log 2-log 3)) :
    ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, 1 < A → ∀ q h : ℕ, 0 < q → 0 < h →
      ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ e : ℕ, ∃ n : ℕ, n ≡ e [MOD h] ∧
      ∀ r : ℕ, ∃ t : Finset ℕ, X^α ≤ (t.card:ℝ) ∧ ∀ b ∈ t,
        X ≤ (b:ℝ) ∧ (b:ℝ) < A*X ∧ b ≡ r [MOD q] ∧
        (let step := fun m : ℕ => if m % 2 = 0 then m/2 else (3*m+1)/2
         step^[n] b = 1 ∧ ∀ j < n, step^[j] b ≠ 1) ∧ c*log b < n := by
  obtain ⟨α,hα,hs⟩ := Classes.slow uniform_menu hu he hc
  refine ⟨α,hα,?_⟩
  intro A hA q h hq hh
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp (hs A hA q h hq hh)
  exact ⟨max X₀ 1,le_max_right _ _,fun X hx => hX X ((le_max_left _ _).trans hx)⟩

end Extreme

#print axioms Extreme.uniform_menu
#print axioms Extreme.coefficient_bounds
#print axioms Extreme.every_interval_slow
#print axioms Extreme.extremal_lower_bound
#print axioms Extreme.Classes.entrance
#print axioms Extreme.shared_clocks
#print axioms Extreme.every_class_slow
