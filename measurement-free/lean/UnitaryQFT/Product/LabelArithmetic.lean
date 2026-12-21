import UnitaryQFT.Decoder.SortCircuit
import UnitaryQFT.Encoding.GroupBitsTests

/-! Arithmetic for the labels of Appendix G. Computations are clean
reversible circuits that may be used inside any subsequent operation.
An exact word carries an explicit range bound so comparisons always
use the intended natural-number values. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort

variable {X Y : Type} [Reg X] [Reg Y] {a b d n : ℕ}

theorem controlled_value {u : X → Bool} {v : X → Y} (hu : Computes u a) (hv : Computes v b)
    (w : Y) : Computes (fun x => if u x then v x else w) (a+b+width Y*180) :=
  (hu.pair hv).seq (choose_cost Projection.fst Projection.snd (Projection.const w))

structure ExactWord (d : ℕ) (u : X → ℕ) (c : ℕ) : Prop where
  bound : ∀ x, u x < 2^d
  circuit : Computes (fun x => (u x : Word d)) c

namespace ExactWord

variable {u v : X → ℕ}

theorem val (hu : ExactWord d u a) (x : X) :
    (↑(u x) : Word d).val = u x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hu.bound x)]

theorem const {x : ℕ} (h : x < 2^d) :
    ExactWord d (fun _ : X => x) 0 :=
  ⟨fun _ => h, Computes.proj (Projection.const _)⟩

theorem field {f : X → Word n} (hf : Projection f) (hn : n ≤ d) :
    ExactWord d (fun x => (f x).val) 0 :=
  ⟨fun x => (ZMod.val_lt (f x)).trans_le (Nat.pow_le_pow_right (by decide) hn),
    Computes.proj ((Projection.widen n d).comp hf)⟩

/-- Left shifting by a constant is just wiring, with zeros in the
unused positions. -/
theorem shifted {f : X → Word n} (hf : Projection f) {k : ℕ} (hk : k+n ≤ d) :
    ExactWord d (fun x => 2^k * (f x).val) 0 := by
  refine ⟨fun x => ?_,?_⟩
  · have hh := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (f x)) (by positivity : 0 < 2^k)
    rw [←pow_add] at hh
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) hk)
  · apply Computes.proj
    simpa only [scaled, Nat.sub_sub_self (by omega : k ≤ d), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] using ((Projection.scaledWord n d (d-k)).comp hf)

theorem plus (hu : ExactWord d u a) (hv : ExactWord d v b)
    (h : ∀ x, u x + v x < 2^d) :
    ExactWord d (fun x => u x + v x) (a+b+addBudget d) :=
  ⟨h,by simpa only [Nat.cast_add] using hu.circuit.plusWords hv.circuit⟩

theorem test (hu : ExactWord d u a) (t : ℕ) :
    Computes (fun x => decide (t ≤ u x)) (a+(282*d+289)) := by
  simpa only [hu.val] using hu.circuit.seq (Computes.threshold d t)

theorem below (hu : ExactWord d u a) (t : ℕ) :
    Computes (fun x => decide (u x < t)) (a+(282*d+289)+5) := by
  convert (hu.test t).negate using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

/-- A natural-number subtraction must return zero on underflow.
One comparison controls the choice between zero and the difference. -/
theorem sub (hu : ExactWord d u a) (hv : ExactWord d v b) :
    ExactWord d (fun x => u x - v x) (a+b+600*(d+1)) := by
  refine ⟨fun x => (Nat.sub_le _ _).trans_lt (hu.bound x),?_⟩
  have hc := (less_cost (X:=Word d × Word d) (q:=d) Projection.fst Projection.snd).negate
  have hf := (hu.circuit.pair hv.circuit).seq
    (controlled_value hc (difference_compute d) (0:Word d))
  convert hf.mono (show _ ≤ a+b+600*(d+1) by rw [width_word]; omega) using 1
  funext x
  rw [hu.val, hv.val]
  by_cases h : u x < v x
  · simp [h, Nat.sub_eq_zero_of_le h.le]
  · simp [h, Nat.cast_sub (le_of_not_gt h)]

theorem truncate (hu : ExactWord d u a) (r : ℕ) :
    Computes (fun x => (u x : Word r)) a := by
  simpa only [hu.val] using hu.circuit.map (Projection.widen d r)

end ExactWord
end UnitaryQFT.Product.Cyclic.Fixed.Tiny
