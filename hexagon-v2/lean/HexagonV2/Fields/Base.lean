import HexagonV2.Fields.Wires

/-!
# Integer values read from the field

The product of the word index and the word width is a fixed shift.
Only a constant number of quantities are combined per slot.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

namespace Eval

variable {f g' : Field p → ℕ}

theorem less (h : Eval p k a f) (r : Eval p m b g') (ht : compareCost t)
    (hp : 16 ≤ p) (hk : k ≤ 32) (hm : m ≤ 32) :
    Linear p (a+b+t+10) (fun x => decide (f x < g' x)) := by
  have he := (h.compare r ht hp hk hm).comp.seq (Pick.fst Bool Bool).compute
  exact Cost.of_comp he (by rw [width_bool]; ring_nf; omega) (by ring_nf; omega)

theorem same (h : Eval p k a f) (r : Eval p m b g') (ht : compareCost t)
    (hp : 16 ≤ p) (hk : k ≤ 32) (hm : m ≤ 32) :
    Linear p (a+b+t+10) (fun x => decide (f x = g' x)) := by
  have he := (h.compare r ht hp hk hm).comp.seq (Pick.snd Bool Bool).compute
  exact Cost.of_comp he (by rw [width_bool]; ring_nf; omega) (by ring_nf; omega)

theorem zero (p : ℕ) : Eval p 1 80 (fun _ => 0) := number (Nat.zero_le _)
theorem one (p : ℕ) : Eval p 1 80 (fun _ => 1) := number Nat.one_le_two_pow

theorem small (hm : m ≤ 2^p) : Eval p 1 80 (fun _ => m) :=
  number (hm.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem header (p : ℕ) : Eval p 1 140 (fun x => x.2.1.val) :=
  wordValue (by omega) (Wires.group p)

theorem index (p : ℕ) : Eval p 1 140 (fun x => word x.2.2.1) :=
  wordValue (by omega) (Wires.wordIndex p)

theorem first (p : ℕ) : Eval p 1 140 (fun x => left x.2.2.1) :=
  wordValue (by omega) (Wires.leftIndex p)

theorem last (p : ℕ) : Eval p 1 140 (fun x => right x.2.2.1) :=
  wordValue (by omega) (Wires.rightIndex p)

theorem digit (hp : 16 ≤ p) : Eval p 1 140 (fun x => x.2.2.2.val) :=
  wordValue (by omega) (Wires.digit p)

theorem base (hq : q ≤ 2^p) (hk : ∃ j, q = 2^j) :
    Eval p 1 140 (fun x => q * word x.2.2.1) :=
  location hq hk (Wires.wordIndex p)

theorem segment (hD : D+2 ≤ p) : Eval p 1 80 (fun _ => 2^D) :=
  small (Nat.pow_le_pow_right (by decide) (by omega))

theorem third (hD : D+2 ≤ p) : Eval p 1 80 (fun _ => 2*2^D) := by
  apply small
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem three (hp : 16 ≤ p) : Eval p 1 80 (fun _ => 3) :=
  small (by have := Nat.lt_two_pow_self (n:=p); omega)

theorem filler (hp : 16 ≤ p) : Eval p 1 80 (fun _ => 3*p) := by
  apply number
  rw [two_mul,pow_add]
  have := Nat.lt_two_pow_self (n:=p)
  exact Nat.mul_le_mul (by omega) (by omega)

end Eval

end HexagonV2.Ports
