import ExtremeStopping.Tables.Density
import ExtremeStopping.Tables.Pay
import ExtremeStopping.Entropy.Repair

/-!
# Deterministic repair of a growing menu

At each fixed low target the next pre-repair frequencies have mean one.
A map can keep the target digit or move all extensions from an alternative
digit to this one. Its charge is the additional clock, offset by a multiple
of the change in log density. The same repaired table works for the entire
selected fibre, not just for a single realizing word.
-/

namespace Extreme.Book
open CollatzEntropyBlock Real Finset Filter
open scoped Classical
noncomputable section
variable {d M L : ℕ}

def Repairs (A : Batch d M L) (s H : ℕ) : Prop :=
  ∀ F : Lot, ∀ l S x : ℕ, (∀ w ∈ F, w.length = l ∧ clk w = S) →
    ∀ i j : Block d, ∃ B : Batch d M L,
      B.S ≤ s + (if i = j then 0 else H) ∧
      (meet (pack F A.A) (x+3^l*i.val)).card ≤ (meet (pack F B.A) (x+3^l*j.val)).card

def penalty (t : Book d M L) (c : ℝ) (b x : ℕ) : ℝ :=
  time t b - c*log (density t b x)

theorem extend_density (t : Book d M L) (hM : 0 < M) (b x : ℕ) :
    ∑ i : Block d, density t (b+1) (x+3^(d*b)*i.val) =
      Fintype.card (Block d) * density t b x := by
  have h := density_sum t hM b 1 x
  rw [Nat.mul_one] at h
  exact h

variable {s H : ℕ} {A : Batch d M L}
  {τ q : ℝ}

def RepairMap (d : ℕ) (τ q : ℝ) : Prop :=
  ∀ f : Block d → ℝ, (∀ i, 0 ≤ f i) → (∑ i, f i) = Fintype.card (Block d) →
    ∃ g : Block d → Block d, (∀ i, 0 < f (g i)) ∧
      ∑ i, ((if g i=i then 0 else 1 : ℝ) - q * log (f (g i))) ≤ Fintype.card (Block d) * τ

theorem pay (hM : 0 < M) (op : Repairs A s H) (hl : 0 ≤ q)
    (repair : RepairMap d τ q) (t : Book d M L) (b x : ℕ)
    (h : 0 < density t b x) :
    ∃ T : Block d → Book d M L,
      (∀ i, 0 < density (T i) (b+1) (x+3^(d*b)*i.val)) ∧
      ∑ i, penalty (T i) (H*q) (b+1) (x+3^(d*b)*i.val) ≤
        Fintype.card (Block d) * (penalty t (H*q) b x + s + H*τ) := by
  let u := put t b A
  let z (i : Block d) := x+3^(d*b)*i.val
  let f (i : Block d) := density u (b+1) (z i) / density t b x
  have he : density u b x = density t b x := by
    unfold density count legalLot
    rw [(put_pre t A (le_refl b)).1]
  have hf : ∑ i, f i = Fintype.card (Block d) := by
    simp only [f,z,div_eq_mul_inv,←sum_mul,extend_density u hM,he]
    rw [mul_assoc,mul_inv_cancel₀ h.ne',mul_one]
  obtain ⟨g,hg,havg⟩ := repair f (fun i => div_nonneg (density_nn _ _ _) h.le) hf
  choose B hB hcard using fun i => op (lot t b) (d*b) (time t b) x (homogeneous t b) (g i) i
  let T (i : Block d) := put t b (B i)
  have better (i : Block d) :
      density t b x * f (g i) ≤ density (T i) (b+1) (z i) := by
    unfold f
    rw [mul_div_cancel₀ _ h.ne']
    apply div_le_div_of_nonneg_right _ (pow_pos (factor_pos d hM) _).le
    unfold count legalLot u T
    rw [(put_next t b A).1,(put_next t b (B i)).1]
    exact Nat.cast_le.mpr (hcard i)
  have diff (i : Block d) :
      penalty (T i) (H*q) (b+1) (z i) ≤
        penalty t (H*q) b x + s +
          H*((if g i=i then 0 else 1 : ℝ) - q*log (f (g i))) := by
    have hn := log_le_log (mul_pos h (hg i)) (better i)
    rw [log_mul h.ne' (hg i).ne'] at hn
    have htime : (time (T i) (b+1):ℝ) ≤
        time t b + (s:ℝ) + H*(if g i=i then 0 else 1 : ℝ) := by
      rw [show time (T i) (b+1) = time t b + (B i).S from (put_next t b (B i)).2]
      have hB' := (Nat.cast_le (α:=ℝ)).mpr (hB i)
      by_cases hsame : g i = i <;> simp [hsame,add_assoc] at hB' ⊢ <;> exact hB'
    unfold penalty
    linarith only [htime,mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ)≤H*q)]
  refine ⟨T,fun i => (mul_pos h (hg i)).trans_le (better i),?_⟩
  refine (sum_le_sum (fun i _ => diff i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (α:=ℝ) H)]

/-- The selected table may depend on the whole target. At each extension
the low target alone fixes the table already selected so far. -/
theorem accrue (hM : 0 < M) (op : Repairs A s H) (hl : 0 ≤ q)
    (repair : RepairMap d τ q) (b : ℕ) :
    ∃ T : Block (d*b) → Book d M L,
      (∀ x, 0 < density (T x) b x.val) ∧
      ∑ x, penalty (T x) (H*q) b x.val ≤
        Fintype.card (Block (d*b)) * ((s + H*τ)*b) := by
  induction b with
  | zero =>
    exact ⟨fun _ _ => A,by simp,by simp [penalty]⟩
  | succ b ih =>
    obtain ⟨T,hpos,hpen⟩ := ih
    choose F hp hsum using (fun x : Block (d*b) => pay hM op hl repair (T x) b x.val (hpos x))
    rw [Nat.mul_succ]
    let E := joinEquiv (d*b) d
    let U : Block (d*b+d) → Book d M L := fun w => F (E.symm w).1 (E.symm w).2
    have he (x : Block (d*b)) (i : Block d) : U (E (x,i)) = F x i := by
      unfold U
      rw [Equiv.symm_apply_apply]
    have hv (x : Block (d*b)) (i : Block d) :
        (E (x,i)).val = x.val+3^(d*b)*i.val := join_eq x i
    refine ⟨U,?_,?_⟩
    · intro w
      obtain ⟨⟨x,i⟩,rfl⟩ := E.surjective w
      rw [he,hv]
      exact hp x i
    · rw [← Equiv.sum_comp E (fun w => penalty (U w) (H*q) (b+1) w.val), Fintype.sum_prod_type]
      simp_rw [he,hv]
      refine (sum_le_sum (fun x _ => hsum x)).trans ?_
      rw [← Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul,
        ←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
        nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_left hpen
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Block d)))]

theorem repairs_of_menu {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s)
    {H : ℕ} (hH : 2*3^d ≤ H) :
    ∃ A : Batch d ((s-2).choose (d-2)) (s+2*3^d), Repairs A s H := by
  obtain ⟨A,_,h⟩ := correction_menu hd hs
  refine ⟨A,?_⟩
  intro F l S x hf i j
  obtain ⟨B,hB,hc⟩ := h F l S x hf i j
  refine ⟨B,?_,hc⟩
  rw [hB]
  split <;> omega

end
end Extreme.Book
