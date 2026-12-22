import HexagonV2.Arrange.Reversal

/-!
# Adding a signed digit with two unsigned additions
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def sign (x : Word q) : Word q :=
  liftBit (decide ((2^q+1)/2 ≤ x.val))

theorem signed_eq (x : Word q) :
    signed x = (x.val:ℤ) - ↑(sign x).val * ↑(2^q : ℕ) := by
  by_cases h : 2*x.val < 2^q
  · have hh : ¬ (2^q+1)/2 ≤ x.val := by omega
    simp [signed,sign,h,hh,liftBit]
  · have hh : (2^q+1)/2 ≤ x.val := by omega
    have hu := ZMod.val_lt x
    have hw : (1:Word q).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_cast_of_lt (n:=2^q) (show 1 < 2^q by omega)
    simp only [signed,if_neg h,sign,decide_eq_true hh,liftBit]
    simp [hw]

theorem pad_num (w : Row q n) :
    reverseValue (padded w : Row q (n+1)) = reverseValue w * (2^q) := by
  rw [reverseValue,Fin.sum_univ_castSucc,reverseValue,sum_mul]
  have h : (padded w (Fin.last n) : Word q) = 0 := by simp [Scan.padded]
  rw [h,ZMod.val_zero,zero_mul,add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hi : (padded w i.castSucc : Word q) = w i := dif_pos i.isLt
  simp only [hi,Fin.coe_castSucc,Nat.add_sub_cancel,mul_assoc,← pow_succ]
  rw [show n-1-i.val+1=n-i.val by omega]

def positivePart (k : Row q g) : Wide q (g+1) :=
  backwards q (g+1) (padded k)

def trim (x : Wide q n) : Wide q m := x.val

def negativePart (k : Row q g) : Wide q (g+1) :=
  trim (backwards q (g+2) (padded (padded (fun i => sign (k i)) : Row q (g+1))))

theorem split_carry (k : Row q g) :
    (carry k : Wide q (g+1)) = positivePart k - negativePart k := by
  unfold positivePart negativePart trim
  rw [backwards_eq,backwards_eq,ZMod.val_cast_of_lt (reverse_lt _),
    pad_num,pad_num,pad_num]
  suffices carry k = ↑(reverseValue k * 2^q) -
      ↑(reverseValue (fun i => sign (k i)) * 2^q * 2^q : ℕ) by
    rw [this,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [carry,reverseValue,reverseValue,sum_mul,sum_mul,sum_mul]
  simp only [Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [signed_eq,show g-i.val=g-1-i.val+1 by omega,pow_succ]
  push_cast
  ring

theorem sign_cost :
    ∃ c, ∀ q : ℕ, Computes (sign (q:=q)) (c*(q+1)) (c*(q+1)) := by
  obtain ⟨C,h⟩ := Arithmetic.ge_cost
  refine ⟨C+10,?_⟩
  intro q
  have he := Nat.mul_le_mul_left C (Nat.add_le_add_right (round_length q).2 1)
  exact ((h q ((2^q+1)/2)).seq (lift_cost q)).mono (by ring_nf; omega)
    (by ring_nf at he ⊢; omega)

theorem trim_cost (q n m : ℕ) :
    Computes (trim (q:=q) (n:=n) (m:=m)) (10*(q*m)) 9 := by
  have h := ((pick_widen (q*m) (q*n)).compute.input (binary_layout q n)).output
    (binary_layout q m).symm
  rw [width_word] at h
  apply h.change
  intro x
  apply (binary q m).injective
  change binary q m ((binary q m).symm (widen (q*m) (binary q n x))) = _
  rw [RingEquiv.apply_symm_apply,widen,trim,binary_val,map_natCast]

end HexagonV2.Arrange
