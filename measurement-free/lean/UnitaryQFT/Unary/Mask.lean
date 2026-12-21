import UnitaryQFT.Sampling.Calibration

/-! To mark the first x bits, first mark a prefix using the lower bits of x. The high bit determines which half receives this mask. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Unary

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a K P : ℕ}


def initial (x : Word b) (i : Fin (2^b)) : Bool := decide (i.val < x.val)
abbrev Half (b : ℕ) := Bool × Marks (2^b)

def paired (i : Fin (2^(b+1))) : Fin (2^b) :=
  ⟨i.val%2^b,Nat.mod_lt _ (by positivity)⟩

def expand (x : Half b) (i : Fin (2^(b+1))) : Bool :=
  if i.val < 2^b then x.1 || x.2 (paired i) else x.1 && x.2 (paired i)

theorem top (x : Word (b+1)) :
    x.val = (x.val:Word b).val + if bit x b then 2^b else 0 := by
  have hh : x.val / 2^b < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [←pow_succ'];exact ZMod.val_lt x)
  rw [ZMod.val_natCast,bit,Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt hh]
  have hx := Nat.mod_add_div x.val (2^b)
  interval_cases he : x.val / 2^b <;> simp [he] at * <;> omega

theorem split_test (i u v w : ℕ) (b : Bool) (hw : i < v*2) (hu : u < v)
    (he : w = u + if b then v else 0) :
    (if i < v then b || decide (i%v < u) else b && decide (i%v < u)) =
      decide (i < w) := by
  by_cases hh : i < v
  · rw [if_pos hh,Nat.mod_eq_of_lt hh]
    cases b <;> simp at he ⊢ <;> omega
  · rw [if_neg hh,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    cases b <;> simp at he ⊢ <;> omega

theorem step (x : Word (b+1)) :
    expand (b:=b) (bit x b,initial (x.val:Word b)) = initial x := by
  funext i
  exact split_test i.val (x.val:Word b).val (2^b) x.val (bit x b)
    (i.isLt.trans_eq (pow_succ 2 b)) (ZMod.val_lt _) (top x)

end Unary

end UnitaryQFT.Preprocessing.Wired
