import HexagonV2.Scan.Cost

/-!
# Long addition and subtraction from a single scan

Each bit specifies a function from the incoming carry to the outgoing
carry. For subtraction, complement the second operand and start with
carry one. The final carry has zero weight modulo the word size.
-/

noncomputable section
namespace HexagonV2.Scan
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Digit := Bool × Bool

def action (x : Digit) : Step Bool := carryBit x.1 x.2

def emit (c : Bool) (x : Digit × Step Bool) := lowSum x.1.1 x.1.2 (x.2 c)

def sumBits (c : Bool) (x : Fin n → Digit) : Fin n → Bool :=
  fun i => emit c (x i,scan (fun j => action (x j)) i)

def debt (c : Bool) (x : Fin n → Digit) (i : ℕ) : Word n :=
  if before (fun j => action (x j)) i c then 2^i else 0

theorem debt_step (c : Bool) (x : Fin n → Digit) (i : Fin n) :
    weight n i (sumBits c x i) =
      weight n i (x i).1 + weight n i (x i).2 + (debt c x i.val - debt c x (i.val+1)) := by
  let b := before (fun j => action (x j)) i.val c
  have he : debt c x (i.val+1) = weight n i (action (x i) b) * 2 := by
    unfold debt
    rw [before_step _ _ i.isLt,Function.comp_apply,pow_succ]
    change (if action (x i) b then _ else _) = _
    simp [weight,ite_mul]
  rw [he,← add_sub_assoc,eq_sub_iff_add_eq]
  exact weight_split i (x i,b)

theorem sum_bits (c : Bool) (x : Fin n → Digit) :
    ∑ i, weight n i (sumBits c x i) =
      (∑ i, weight n i (x i).1) + (∑ i, weight n i (x i).2) + (if c then 1 else 0) := by
  simp_rw [debt_step]
  rw [sum_add_distrib,sum_add_distrib,Fin.sum_univ_eq_sum_range
    (fun j => debt c x j - debt c x (j+1)),sum_range_sub']
  have hh : (2 : Word n)^n = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^n)
  simp [debt,hh,show before (fun j => action (x j)) 0 = id from rfl]

theorem flip_sum (y : Word n) :
    (∑ i : Fin n, weight n i (!bit y i.val)) = -1-y := by
  have hn : (-1 : Word n) = ((2^n-1 : ℕ) : Word n) := by
    rw [Nat.cast_sub (by have := Nat.two_pow_pos n; omega)]
    rw [ZMod.natCast_self]; simp
  have ht (i : Fin n) : bit (-1 : Word n) i.val = true := by
    rw [hn,bit_cast _ i.isLt,Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
  apply eq_sub_iff_add_eq.mpr
  conv_rhs => rw [← weight_bits (-1 : Word n)]
  conv_lhs => rhs; rw [← weight_bits y]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [ht]
  cases bit y i.val <;> simp [weight]

def chooseDigit (c : Bool) (x : Digit) : Digit := (x.1,x.2 ^^ c)

def operands (c : Bool) (z : Saved n) (i : Fin n) :=
  chooseDigit c (bit z.1 i.val,bit z.2 i.val)

def result (c : Bool) (z : Saved n) : Word n := if c then z.1-z.2 else z.1+z.2

theorem addition (c : Bool) (z : Saved n) :
    (bitsEquiv n).symm (sumBits c (operands c z)) = result c z := by
  let y := sumBits c (operands c z)
  have he : (bitsEquiv n).symm y = ∑ i, weight n i (y i) := by
    conv_lhs => rw [← weight_bits ((bitsEquiv n).symm y)]
    exact sum_congr rfl fun i _ =>
      congrArg (weight n i) (congrFun ((bitsEquiv n).apply_symm_apply y) i)
  rw [he,sum_bits]
  cases c <;> simp [operands,chooseDigit,result,weight_bits,flip_sum]
  abel

end HexagonV2.Scan
