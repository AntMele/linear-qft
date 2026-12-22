import UnitaryQFT.Printer.Word

/-! Integer instructions used for positions, strides and table indices. The power instruction has a separate bound on the exponent. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}

namespace FastNat

theorem add (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i + y i) :=
  op .add u v (u.bits.add v.bits)

theorem sub (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i - y i) :=
  op .sub u v (u.bits.le (fun _ => Nat.sub_le ..))

theorem mul (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i * y i) :=
  op .mul u v (u.bits.mul v.bits)

theorem div (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i / y i) :=
  op .div u v (u.bits.le (fun _ => Nat.div_le_self ..))

theorem mod (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i % y i) :=
  op .mod u v (u.bits.le (fun _ => Nat.mod_le ..))

theorem log (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => Nat.log (x i) (y i)) :=
  op .log u v (v.bits.le (fun _ => Nat.log_le_self ..))

theorem clog (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => Nat.clog (x i) (y i)) :=
  op .clog u v ((v.bits.clog x).narrow)

theorem and (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i &&& y i) :=
  op .and u v (u.bits.le (fun _ => Nat.and_le_left))

theorem shr (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i >>> y i) :=
  op .shr u v (u.bits.le (fun _ => Nat.shiftRight_le ..))

theorem le (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => (decide (x i ≤ y i)).toNat) :=
  op .le u v ((Tiny.const S 1).narrow.le (fun _ => Bool.toNat_le _))

theorem lt (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => (decide (x i < y i)).toNat) :=
  op .lt u v ((Tiny.const S 1).narrow.le (fun _ => Bool.toNat_le _))

theorem eq (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => (decide (x i = y i)).toNat) :=
  op .eq u v ((Tiny.const S 1).narrow.le (fun _ => Bool.toNat_le _))

theorem digit (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => ((x i).testBit (y i)).toNat) :=
  op .digit u v ((Tiny.const S 1).narrow.le (fun _ => Bool.toNat_le _))

theorem succ (u : FastNat S x) : FastNat S (fun i => x i + 1) := u.add (const ..)

theorem power (u : FastNat S x) (v : FastNat S y) (hy : Tiny S y) :
    FastNat S (fun i => x i ^ y i) :=
  op .power u v (u.bits.pow hy)

theorem pow (u : FastNat S x) (b : ℕ) : FastNat S (fun i => x i ^ b) :=
  u.power (const ..) (Tiny.const ..)

theorem sqrt (u : FastNat S x) : FastNat S (fun i => Nat.sqrt (x i)) :=
  op .sqrt u (const S 0) (u.bits.le (fun _ => Nat.sqrt_le_self _))

theorem read (u : FastNat S x) (v : FastNat S y)
    (ht : Narrow S (fun i => S.bank i (x i) (y i))) :
    FastNat S (fun i => S.bank i (x i) (y i)) :=
  op .read u v ht

theorem xor (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => x i ^^^ y i) := by
  apply op .xor u v
  refine (Budget.add u.bits v.bits).le (fun i => Nat.size_le.mpr ?_)
  exact Nat.xor_lt_two_pow
    (Nat.size_le.mp (Nat.le_add_right ..)) (Nat.size_le.mp (Nat.le_add_left ..))

theorem max (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => Max.max (x i) (y i)) := by
  convert (u.sub v).add v using 1
  funext i
  omega

theorem min (u : FastNat S x) (v : FastNat S y) :
    FastNat S (fun i => Min.min (x i) (y i)) := by
  convert u.sub (u.sub v) using 1
  funext i
  omega

end FastNat

end UnitaryQFT.Preprocessing.Wired.Printer
