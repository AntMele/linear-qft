import UnitaryQFT.Printer.Threshold
import UnitaryQFT.Layer.Generate

/-! A digit of either attenuation threshold can be computed without constructing the full threshold. Beyond the first two powers the residues repeat every 18 steps. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}


namespace Fraction

def shrink (k : ℕ) := min k 2 + (k-2)%18

theorem shrink_small (k : ℕ) : shrink k ≤ 19 := by unfold shrink; omega

theorem power {d : ℕ} (h : 2^20 ≡ 2^2 [MOD d]) (k : ℕ) :
    2^k ≡ 2^shrink k [MOD d] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases H : k < 20
    · have E : shrink k = k := by unfold shrink; omega
      rw [E]
    have E : shrink k = shrink (k-18) := by unfold shrink; omega
    rw [E]
    refine Nat.ModEq.trans ?_ (ih (k-18) (by omega))
    simpa only [← pow_add,show 20+(k-20) = k by omega,
      show 2+(k-20) = k-18 by omega] using h.mul_right (2^(k-20))

theorem bit {x d : ℕ} (h : 2^20 ≡ 2^2 [MOD d*2]) {s i : ℕ} (hi : i ≤ s) :
    (x*2^s/d).testBit i = (x*2^shrink (s-i)/d).testBit 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, pow_zero,Nat.div_one]
  have E : x*2^s/(d*2^i) = x*2^(s-i)/d := by
    conv => lhs; rw [← Nat.sub_add_cancel hi, pow_add, ← mul_assoc]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  have H := (power h (s-i)).mul_left x
  rw [E,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (x*2^shrink (s-i)),H]

theorem lookup (fn : FastNat S n) {x d : ℕ} (hx : x < d) (h : 2^20 ≡ 2^2 [MOD d*2]) :
    Map S (fun i => (x*2^n i/d).testBit) := by
  constructor
  intro T r l j hj
  have E := fn.pull l
  apply Fast.branch (P:=fun i => j i ≤ n (r i)) (hj.nat.le E)
  · intro U q w hq
    simp only [bit h (hq _)]
    have F := (E.sub hj.nat).pull w
    have B := (F.min (.const U 2)).add ((F.sub (.const U 2)).mod (.const U 18))
    have Z := (FastNat.const U 2).power B
      ((Tiny.const U 19).le fun _ => shrink_small _)
    exact ((((FastNat.const U x).mul Z).div (.const U d)).digit (.const U 0)).bool
  · intro U q w hq
    have F (i : U) : x*2^n (r (q i))/d < 2^j (q i) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      rw [mul_comm _ d]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by positivity))
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by have := hq i; omega)))
    simp only [Nat.testBit_eq_false_of_lt (F _)]
    exact Fast.fixed U false

end Fraction

theorem Map.cut (fn : FastNat S n) :
    Map S (fun i => (Correction.cut (n i)).testBit) :=
  Fraction.lookup fn (x:=317) (d:=378) (by decide) (by decide)

theorem Map.cutoff (fn : FastNat S n) :
    Map S (fun i => (Layer.cutoff (n i)).testBit) :=
  Fraction.lookup fn (x:=95) (d:=126) (by decide) (by decide)

end UnitaryQFT.Preprocessing.Wired.Printer
