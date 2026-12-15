import ExtremeStopping.Classes.Placement

/-! Transfer a one-sided exact-time supply to all starting classes simultaneously. -/

namespace Extreme.Classes

open Real Finset Filter

/-- No upper restriction is placed on n: the last two gaps can absorb
any additional time. -/
def Pool (v δ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, v*m ≤ n →
    ∃ s : Finset ℕ, exp (δ*m) ≤ (s.card : ℝ) ∧
      ∀ b ∈ s, ¬ 3 ∣ b ∧ First b 1 n ∧
        (1-η)*(2:ℝ)^n ≤ (b:ℝ)*3^m ∧ (b:ℝ)*3^m ≤ 2^n

theorem getPool (menu : UniformMenuTheorem)
    {v : ℝ} (hv : 1 < v) (hG : log 3 < G v) (hvd : log 3 < v*log 2) :
    ∃ δ : ℝ, 0 < δ ∧ Pool v δ := by
  obtain ⟨s,d,hd,hs,hdv,hcard⟩ := exists_large_word_set hv hG
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨w,hdw,hwv⟩ := exists_between ((div_lt_iff₀ hd').mpr hdv)
  have hw : 0 < w := lt_of_le_of_lt (by positivity) hdw
  obtain ⟨B,H,h,hB,hdr,hH⟩ :=
    (menu s d hd hs hcard w ((div_lt_iff₀ hd').mp hdw)).branch hw hwv hvd
  obtain ⟨ε,hε,δ,hδ,hs⟩ := h.supply_lower hB hdr hH
  refine ⟨δ,hδ,?_⟩
  intro η hη
  filter_upwards [hs η hη] with m hm
  intro n hn
  obtain ⟨s,hs,hb⟩ := hm n ((neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hn))
  exact ⟨s,hs,fun b h => (hb b h).2.2⟩

def Hits (α A X : ℝ) (q r n : ℕ) : Prop :=
  ∃ t : Finset ℕ, X^α ≤ (t.card:ℝ) ∧ ∀ x ∈ t,
    X ≤ (x:ℝ) ∧ (x:ℝ) < A*X ∧ x ≡ r [MOD q] ∧ First x 1 n

def Window (p g v A X : ℝ) (m n : ℕ) : Prop :=
  p*log X ≤ m ∧ g*log X ≤ n-v*m ∧
  log X+log A/4 < n*log 2-m*log 3 ∧ n*log 2-m*log 3 ≤ log X+log A/2

private theorem transfer_one {v δ p g A : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hp : 0 < p) (hg : 0 < g) (hA : 1 < A)
    (pool : Pool v δ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ m n : ℕ, Window p g v A X m n → Hits (δ*p/2) A X q r n := by
  obtain ⟨k,hk⟩ := entrance hq
  obtain ⟨d,hd⟩ := hk r
  let η := 1-exp (-(log A/8))
  have ha := log_pos hA
  have hη : 0 < η := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [ha]))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (pool η hη)
  have ht := tendsto_log_atTop.atTop_mul_const hp
  have hu := tendsto_log_atTop.atTop_mul_const hg
  have hh : 0 < exp (log A/8)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hw := (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_mul_const hh
  filter_upwards [ht.eventually (eventually_ge_atTop ((M:ℝ)+2*d)),
    hu.eventually (eventually_ge_atTop (k:ℝ)),hw.eventually (eventually_ge_atTop (2^k)),
    eventually_gt_atTop (2^k*(2:ℝ)),eventually_gt_atTop (0:ℝ)]
    with X hXm hXn hbuf hbig hX
  change (M:ℝ)+2*d ≤ log X*p at hXm
  change (k:ℝ) ≤ log X*g at hXn
  intro m n hwin
  obtain ⟨hm,hn,h1,h2⟩ := hwin
  have hmd : (M:ℝ)+d ≤ m := by linarith only [hXm,hm,Nat.cast_nonneg (α:=ℝ) d]
  have hm' : M+d ≤ m := by exact_mod_cast hmd
  have hnk : (k:ℝ) ≤ n := by
    linarith only [hn,hXn,mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) m)]
  have hk' : k ≤ n := by exact_mod_cast hnk
  have hdn : d ≤ m := by omega
  have hnear : v*((m-d:ℕ):ℝ) ≤ (n-k:ℕ) := by
    rw [Nat.cast_sub hdn,Nat.cast_sub hk']
    linarith only [hn,hXn,mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) d)]
  obtain ⟨s,hs,hb⟩ := hM (m-d) (by omega) (n-k) hnear
  have ht' : X^(δ*p/2) ≤ (s.card:ℝ) := by
    rw [rpow_def_of_pos hX]
    apply le_trans _ hs
    apply exp_le_exp.mpr
    rw [Nat.cast_sub hdn]
    have he : p*log X ≤ 2*((m:ℝ)-d) := by
      linarith only [hm,hXm,Nat.cast_nonneg (α:=ℝ) M]
    linarith only [mul_le_mul_of_nonneg_left he hδ.le]
  have prep : ∀ b : s, ∃ x : ℕ, T^[k] x = b.val ∧
      X ≤ (x:ℝ) ∧ (x:ℝ) < A*X ∧ x ≡ r [MOD q] ∧ First x 1 n := by
    intro b
    obtain ⟨h3,hf,hl,hu⟩ := hb b.val b.property
    obtain ⟨x,hx,hxr,he,hh,hh'⟩ := hd b.val h3
    dsimp [η] at hl
    rw [sub_sub_cancel] at hl
    obtain ⟨lx,ux,hy⟩ := place hA hX hdn hk' hx hh hh' hl hu h1 h2 hbuf hbig
    have hhf := first_extend hy he hf
    rw [Nat.sub_add_cancel hk'] at hhf
    exact ⟨x,he,lx,ux,hxr,hhf⟩
  choose f hf using prep
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((hf a).1.symm.trans ((congrArg (T^[k]) h).trans (hf b).1))
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
    exact ht'
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact (hf b).2

theorem transfer {v δ p g A : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hp : 0 < p) (hg : 0 < g) (hA : 1 < A) (pool : Pool v δ) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ m n : ℕ, Window p g v A X m n → ∀ r : ℕ,
      Hits (δ*p/2) A X q r n := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ i : Fin q, ∀ m n : ℕ, Window p g v A X m n →
      Hits (δ*p/2) A X q i.val n :=
    eventually_all.mpr fun i => transfer_one hv hδ hp hg hA pool hq i.val
  filter_upwards [h] with X hX
  intro m n hw r
  obtain ⟨s,hs,ht⟩ := hX ⟨r%q,Nat.mod_lt _ hq⟩ m n hw
  refine ⟨s,hs,?_⟩
  intro x hx
  obtain ⟨hl,hu,he,hf⟩ := ht x hx
  exact ⟨hl,hu,he.trans (Nat.mod_modEq _ _),hf⟩

end Extreme.Classes
