import UnitaryQFT.Printer.Run
import Mathlib.Data.Nat.Size

/-! The size of an integer and the time to obtain it are separate requirements. For example, an exponent must be small enough to write the resulting power in polynomially many bits. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

def Narrow (S : Frame) (x : S → ℕ) := Tiny S (fun i => (x i).size)

structure FastNat (S : Frame) (x : S → ℕ) : Prop where
  quick : Quick S (fun i => .num (x i))
  bits : Narrow S x

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}

theorem Narrow.le (u : Narrow S x) (t : ∀ i, y i ≤ x i) : Narrow S y :=
  Budget.le u (fun i => Nat.size_le_size (t i))

theorem Tiny.narrow (u : Tiny S x) : Narrow S x :=
  u.le fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem Narrow.pull (u : Narrow S x) (h : Over T S r) : Narrow T (fun i => x (r i)) :=
  Budget.pull u h

theorem FastNat.pull (u : FastNat S x) (h : Along T S r) : FastNat T (fun i => x (r i)) :=
  ⟨u.quick.pull h,u.bits.pull h.toOver⟩

theorem FastNat.const (S : Frame) (k : ℕ) : FastNat S (fun _ => k) :=
  ⟨Quick.literal S k,(Tiny.const S k).narrow⟩

theorem narrow_add (m n : ℕ) : (m+n).size ≤ m.size+n.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have hu := (Nat.lt_size_self m).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m.size n.size))
  have hv := (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left n.size m.size))
  omega

theorem narrow_mul (m n : ℕ) : (m*n).size ≤ m.size+n.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem Narrow.add (u : Narrow S x) (v : Narrow S y) :
    Narrow S (fun i => x i+y i) :=
  ((Budget.add u v).inc).le (fun _ => narrow_add ..)

theorem Narrow.mul (u : Narrow S x) (v : Narrow S y) :
    Narrow S (fun i => x i*y i) :=
  (Budget.add u v).le (fun _ => narrow_mul ..)

theorem Narrow.pow (u : Narrow S x) (v : Tiny S y) :
    Narrow S (fun i => x i ^ y i) := by
  apply ((Budget.product u v).inc).le
  intro i
  dsimp only
  generalize x i = n
  generalize y i = m
  induction m with
  | zero => simp [Nat.size_one]
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (narrow_mul ..).trans (by omega)

theorem Narrow.clog (u : Narrow S y) (x : S → ℕ) :
    Tiny S (fun i => Nat.clog (x i) (y i)) := by
  refine Budget.le u fun i => ?_
  by_cases hx : 1 < x i
  · exact (Nat.clog_le_iff_le_pow hx).mpr
      ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_left hx _))
  · simp [Nat.clog_of_left_le_one (le_of_not_gt hx)]

theorem FastNat.op (o : Op) (u : FastNat S x) (v : FastNat S y)
    (ht : Narrow S (fun i => o.apply (S.bank i) (x i) (y i))) :
    FastNat S (fun i => o.apply (S.bank i) (x i) (y i)) := by
  obtain ⟨a,ha,ca⟩ := u.quick
  obtain ⟨b,hb,cb⟩ := v.quick
  have hh := Tiny.pow (((Budget.add u.bits v.bits).add ht).add (Tiny.const S 2)) 4
  refine ⟨⟨.op o a b,fun i => ?_,((ca.add cb).add hh).le (fun i => ?_)⟩,ht⟩
  · change Cell.num (o.apply (S.bank i) (Out S a i).val (Out S b i).val) = _
    rw [ha,hb]
    rfl
  · change Time S a i + Time S b i + price (Out S a i).val (Out S b i).val
      (o.apply (S.bank i) (Out S a i).val (Out S b i).val) ≤ _
    rw [ha,hb]
    exact le_rfl

end UnitaryQFT.Preprocessing.Wired.Printer
