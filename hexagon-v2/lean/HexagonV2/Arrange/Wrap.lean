import HexagonV2.Arrange.Words

/-!
# Carries in the overlapping input words

In a double word the high digit increases precisely when adding
the next input word makes the low digit wrap around. In the inverse
direction the low output digit detects the wrap.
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


variable {M : ℕ} [NeZero M]

def liftBit (b : Bool) : ZMod M := if b then 1 else 0

def wrap (x y : ZMod M) := decide ((x+y).val < x.val)

theorem wrap_split (x y : ZMod M) :
    x.val+y.val = M*(liftBit (M:=M) (wrap x y)).val + (x+y).val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  by_cases h : x.val+y.val < M
  · have hh : (x+y).val = x.val+y.val := by rw [ZMod.val_add,Nat.mod_eq_of_lt h]
    simp [wrap,liftBit,hh]
  · have hh : (x+y).val = x.val+y.val-M := by
      rw [ZMod.val_add,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have he : x.val+y.val-M < x.val := by omega
    have hu : (1:ZMod M).val = 1 := ZMod.val_one'' (by omega)
    simp only [wrap,hh,decide_eq_true he,liftBit,ite_true,hu,mul_one]
    omega

theorem pair_add (a b : ZMod M) :
    (↑(M*a.val) : ZMod (M^2)) + ↑(M*b.val) = ↑(M*(a+b).val) := by
  rw [← Nat.cast_add,← Nat.mul_add,ZMod.val_add,ZMod.natCast_eq_natCast_iff,sq]
  exact ((Nat.mod_modEq _ M).mul_left' M).symm

theorem pair_transfer (x t y : ZMod M) :
    pair t y + (x.val : ZMod (M^2)) = pair (t + liftBit (wrap x y)) (x+y) := by
  simp only [pair,Nat.cast_add]
  rw [← pair_add,add_assoc,add_comm (y.val:ZMod (M^2)),← Nat.cast_add,wrap_split x y]
  rw [Nat.cast_add,add_assoc]

def next (z : ZMod M × ZMod M) (b : Bool) :=
  decide (z.2.val < (z.1-liftBit b).val)

def labels (x : Fin (g+1) → ZMod M) (d : Fin g → ZMod M) (i : Fin (g+1)) : Bool :=
  Fin.cases false (fun j => wrap (x j.castSucc) (d j)) i

def afterHigh (x : Fin (g+1) → ZMod M) (d : Fin g → ZMod M) (i : Fin (g+1)) :=
  x i + liftBit (labels x d i)

def afterLow (x : Fin (g+1) → ZMod M) (d : Fin g → ZMod M) (i : Fin g) :=
  x i.castSucc + d i

def follow (z : (Fin (g+1) → ZMod M) × (Fin g → ZMod M)) (i : Fin g) :=
  next (z.1 i.castSucc,z.2 i)

omit [NeZero M] in
theorem label_next (x : Fin (g+1) → ZMod M) (d : Fin g → ZMod M) (j : Fin g) :
    follow (afterHigh x d,afterLow x d) j (labels x d j.castSucc) =
      labels x d j.succ := by
  simp [follow,next,afterHigh,afterLow,labels,wrap]

omit [NeZero M] in
theorem read_label (x : Fin (g+1) → ZMod M) (d : Fin g → ZMod M) (i : Fin (g+1)) :
    before (follow (afterHigh x d,afterLow x d)) i.val false = labels x d i := by
  induction i using Fin.induction with
  | zero => simp [labels,before]
  | succ j ih =>
    rw [Fin.val_succ,before_step _ _ j.isLt,Function.comp_apply]
    change before _ j.val _ = _ at ih
    rw [ih]
    exact label_next _ _ _

end HexagonV2.Arrange
