import HexagonV2.Overlap.Coordinates

/-!
# Fourier phases of the recombined output

We first treat the output as an integer, using the centered high
digits. The character then removes the multiple of the modulus.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

theorem character (a b : ℤ) :
    ZMod.stdAddChar ((a:ZMod M) * (b:ZMod M)) = turn ((a:ℝ)*b / M) := by
  rw [← Int.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_intCast,turn,phase]
  push_cast
  ring_nf

theorem periodic (a : ℤ) : turn (a:ℝ) = 1 := by
  rw [turn,phase]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  ring

theorem turn_sum {ι : Type} [Fintype ι] (f : ι → ℝ) :
    turn (∑ i, f i) = ∏ i, turn (f i) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,turn_add,ih]

def lifted (z : Middle M g) (i : Fin g) : ℤ :=
  ((low z i.succ).val:ℤ)+M*signed (high z i)

theorem lifted_cast (z : Middle M g) (i : Fin g) :
    (lifted z i : ZMod (M^2)) = z.1 i := by
  have hh (k w : ZMod M) :
      ((w.val:ℤ)+M*signed k : ℤ) = ↑(M*k.val+w.val) ∨
      ((w.val:ℤ)+M*signed k : ℤ) = ↑(M*k.val+w.val) - ↑(M^2 : ℕ) := by
    unfold signed
    split
    · left; push_cast; ring
    · right; push_cast; ring
  have he (k w : ZMod M) :
      (((w.val:ℤ)+M*signed k : ℤ) : ZMod (M^2)) = pair k w := by
    rcases hh k w with h|h <;> rw [h] <;> simp [pair]
    exact (Nat.cast_pow M 2).symm.trans (ZMod.natCast_self (M^2))
  rw [lifted,he]
  simp only [low,high,Fin.cons_succ]
  exact (join M).apply_symm_apply _

theorem value (z : Middle M g) :
    (reverseValue (low z) : ℤ) + carry (high z) =
    z.2.val * (M:ℤ)^g + ∑ i, lifted z i * (M:ℤ)^(g-1-i.val) := by
  rw [reverse_step,carry,reverseValue,Int.natCast_add,Nat.cast_sum,add_assoc,
    ← sum_add_distrib]
  congr 1
  · simp [low]
  · apply sum_congr rfl
    intro i _
    rw [show g-i.val=g-1-i.val+1 by omega,pow_succ,lifted]
    push_cast; ring

theorem global (x : ZMod (M^(g+1))) (z : Middle M g) :
    ZMod.stdAddChar (x*(decode z).1) =
      turn ((x.val:ℝ)*z.2.val/M) *
      ∏ i, turn ((x.val:ℝ)*lifted z i/(M:ℝ)^(i.val+2)) := by
  have ha : ((x.val:ℤ) : ZMod (M^(g+1))) = x := by simp
  have hb : (((reverseValue (low z):ℤ) + carry (high z) : ℤ) :
      ZMod (M^(g+1))) = (decode z).1 := by simp [decode]
  conv_lhs => rw [← hb,← ha,character,value]
  push_cast
  rw [mul_add,add_div,turn_add,mul_sum,Finset.sum_div,turn_sum]
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  congr 1
  · rw [pow_succ (M:ℝ) g]; congr 1; field_simp
  · apply prod_congr rfl
    intro i _
    congr 1
    have hh : (M:ℝ)^(g+1) = M^(g-1-i.val)*(M:ℝ)^(i.val+2) := by
      rw [← pow_add]; congr 1; omega
    rw [hh]; field_simp

def beta (x : ZMod (M^(g+1))) (i : Fin g) : ℝ :=
  ((x.val % M^i.val : ℕ) : ℝ)/(M:ℝ)^i.val

theorem beta_mem (x : ZMod (M^(g+1))) (i : Fin g) :
    0 ≤ beta x i ∧ beta x i < 1 := by
  have hp := pow_pos (NeZero.pos M) i.val
  have hr : 0 < (M:ℝ)^i.val := by exact_mod_cast hp
  exact ⟨by unfold beta; positivity,(div_lt_one hr).mpr (by exact_mod_cast Nat.mod_lt x.val hp)⟩

theorem separate (x : ZMod (M^(g+1))) (i : Fin g) :
    (x.val:ℝ)/(M:ℝ)^(i.val+2) =
      ((x.val/M^(i.val+2) : ℕ):ℝ) +
      (M*(digit x i.succ).val + ((digit x i.castSucc).val:ℝ) + beta x i)/(M:ℝ)^2 := by
  have split (p : ℕ) :
      (x.val / M^p : ℕ)%M + M*(x.val/M^(p+1)) = x.val / M^p := by
    rw [pow_succ M p,← Nat.div_div_eq_div_mul,Nat.mod_add_div]
  have hn : x.val % M^i.val + M^i.val * ((digit x i.castSucc).val +
      M*((digit x i.succ).val + M*(x.val/M^(i.val+2)))) = x.val := by
    rw [digit_val,digit_val,Fin.coe_castSucc,Fin.val_succ,split (i.val+1),split,Nat.mod_add_div]
  have hr := congrArg (Nat.cast (R := ℝ)) hn
  push_cast at hr
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [beta,show (M:ℝ)^(i.val+2) = M^i.val*(M:ℝ)^2 by rw [pow_add]]
  field_simp
  linarith

end HexagonV2.Overlap
