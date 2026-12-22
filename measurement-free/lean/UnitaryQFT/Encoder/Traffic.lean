import UnitaryQFT.Encoder.Codes

/-! Count the machine steps used to fill the neighbor tables. Each edge is queried once, even though its destination occurs in both directions of the circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

open Exact.Run

def visits (r : Reader) : ℕ → ℕ
  | 0 => 0
  | p+1 => visits r p + width r (p+1) * 1024

def lookupSteps (r : Reader) : ℕ → ℕ
  | 0 => 0
  | p+1 => lookupSteps r p + (width r (p+1)*1024)*Decoder.polyCost 64 2 (width r (p+1))

theorem visits_le (r : Reader) (p : ℕ) : visits r p ≤ 2048 * width r p := by
  induction p with
  | zero => simp [visits]
  | succ p ih => rw [visits,width_step];omega

theorem steps_le (r : Reader) (p : ℕ) :
    lookupSteps r p ≤ visits r p * Decoder.polyCost 64 2 (width r p) := by
  induction p with
  | zero => simp [lookupSteps,visits]
  | succ p ih =>
    rw [lookupSteps,visits,add_mul]
    exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left _
      (Decoder.polyCost_mono _ _ (by rw [width_step];omega)))) _

theorem bit_lengths {n : ℕ} (hn : 0 < n) :
    LinearQFT.bits (n+2) ≤ 3*digits n := by
  have hh : LinearQFT.bits n ≤ digits n :=
    bits_le (digits_pos hn) (lt_of_lt_of_le (by omega : n < 2*n)
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  have hu := bits_add n 2
  have ht := digits_pos hn
  have _hu : LinearQFT.bits 2 ≤ 2 := bits_le (by decide) (by decide)
  omega

theorem steps_width (r : Reader) (p : ℕ) :
    lookupSteps r p ≤ (2048*64*9)*quasi 2 (width r p) := by
  refine (steps_le r p).trans ((Nat.mul_le_mul (visits_le r p)
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (bit_lengths (width_pos r p)) 2))).trans_eq ?_)
  rw [quasi]
  ring

def tableFactor (r : Reader) := (2048*64*9)*stretch 2 (width r 0+4)

def prepare (r : Reader) {I : Type} [Fintype I] [DecidableEq I] (e : Index I) :
    Charged (Net I (Fin (output r e.count))) :=
  ⟨build r e,lookupSteps r (index r e.count)⟩

theorem prepare_bound (r : Reader) {I : Type} [Fintype I] [DecidableEq I] (e : Index I)
    (hn : 0 < e.count) : (prepare r e).cost ≤ tableFactor r * quasi 2 e.count := by
  rw [tableFactor,mul_assoc]
  exact (steps_width r (index r e.count)).trans
    (Nat.mul_le_mul_left _ (quasi_scale _ hn (width_ratio r hn)))

end Encoder

end UnitaryQFT.Preprocessing.Wired
