import FiveTree.Tree.Step

/-!
# An exact integer identity for every path containing an odd step

The starting phase is e, the interior word w and the terminal whole
period count k describe the odd gaps. The r initial even steps
correspond to the final padding in the inverse direction.
-/

namespace Five

def days (e : Fin 4) (k : ℕ) (w : Word) (r : ℕ) := r + (4*k + (clk w + (1+e.val)))

def rest (k : ℕ) (w : Word) : ℤ := 2^(4*k)*(bias w:ℤ) + 5^w.length

def Path (n : ℕ) (z y : ℤ) (e : Fin 4) (k : ℕ) (w : Word) (r : ℕ) : Prop :=
  n = days e k w r ∧
    (2:ℤ)^n*z = 5^(w.length+1)*y + 2^r*rest k w

variable {n k r j : ℕ} {z y : ℤ} {e : Fin 4} {w : Word}

theorem path_double (h : y = 2*T y) :
    Path (n+1) z y e k w (r+1) ↔ Path n z (T y) e k w r := by
  unfold Path days
  apply and_congr
  · omega
  · rw [pow_succ',pow_succ' (2:ℤ) r]
    constructor <;> intro he <;>
      linarith only [he,congrArg (fun a => (5:ℤ)^(w.length+1)*a) h]

theorem rest_last (j : ℕ) (w : Word) (a : Letter) :
    rest j (w ++ [a]) =
      2^(4*j+a.e.val+1)*rest a.k w + 5^(w.length+1) := by
  simp only [rest,bias_last,tailCost,List.length_append,List.length_singleton]
  push_cast
  rw [show 4*j+a.e.val+1=4*j+(1+a.e.val) by omega,pow_add]
  ring

theorem path_advance (h : 2*T y = 5*y+1) (a : Letter) :
    Path (n+1) z y e j (w ++ [a]) 0 ↔ Path n z (T y) e a.k w (4*j+a.e.val) := by
  unfold Path days
  rw [List.length_append,List.length_singleton,clk_append,clk_cons,clk_nil,rest_last]
  apply and_congr
  · unfold cost tailCost; omega
  · rw [pow_zero,one_mul,pow_succ' (2:ℤ) n,pow_succ' (2:ℤ) (4*j+a.e.val),
      pow_succ' (5:ℤ) (w.length+1)]
    constructor <;> intro he <;>
      linarith only [he,congrArg (fun a => (5:ℤ)^(w.length+1)*a) h]

theorem path_first (h : 2*T y = 5*y+1) (hday : n = 4*k+e.val) :
    Path (n+1) z y e k [] 0 ↔ T y = 2^n*z := by
  have hdays : n+1 = days e k [] 0 := by simp only [days,clk_nil]; omega
  simp only [Path,hdays.symm,true_and,rest,bias_nil,Nat.cast_zero,mul_zero,List.length_nil,
    zero_add,pow_zero,pow_one,one_mul,pow_succ' (2:ℤ) n]
  constructor <;> intro he <;> linarith only [he,h]

theorem has_path (hy : T^[n] y = z) :
    y = 2^n*z ∨ ∃ (e : Fin 4) (k : ℕ) (w : Word) (r : ℕ), Key z e ∧ Path n z y e k w r := by
  induction n generalizing y with
  | zero => exact Or.inl (by simpa using hy)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hy
    rcases ih hy with hh|⟨e,k,w,r,key,hw⟩
    · by_cases even : y%2=0
      · exact Or.inl (by rw [T_even even,hh,pow_succ',mul_assoc])
      · have h := T_odd even
        let e : Fin 4 := ⟨n%4,by omega⟩
        have hd : n = 4*(n/4)+e.val := by dsimp [e]; omega
        refine Or.inr ⟨e,n/4,[],0,?_,(path_first h hd).mpr hh⟩
        have hp : (2:ℤ)^(4*(n/4))*(2^(1+e.val)*z) ≡ 1 [ZMOD 5] := by
          rw [←mul_assoc,←pow_add,show 4*(n/4)+(1+e.val) = n+1 by omega,
            pow_succ',mul_assoc,←hh,h]
          simp [Int.ModEq]
        simpa only [one_mul] using ((period (n/4)).mul_right _).symm.trans hp
    · right
      by_cases even : y%2=0
      · exact ⟨e,k,w,r+1,key,(path_double (T_even even)).mpr hw⟩
      · let a : Letter := ⟨k,⟨r%4,by omega⟩⟩
        refine ⟨e,r/4,w ++ [a],0,key,(path_advance (T_odd even) a).mpr ?_⟩
        rw [show 4*(r/4)+a.e.val = r by dsimp [a]; omega]
        exact hw

end Five
