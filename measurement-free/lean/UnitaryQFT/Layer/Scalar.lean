import UnitaryQFT.Layer.Selector

/-! Prepare the calibrated scalar on an explicit word so it can be amplified along with the seed. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

open Calibration BitPlans BitPlans.Code
variable {m j : ℕ} {u : Cuts}


def tune (u : Cuts) (m : ℕ) :=
  seq (seq (Wired.mix m) (selector u m)) (adj (Wired.mix m))

noncomputable def scalar (u : Cuts) (m : ℕ) :=
  (plusGate m)ᴴ * (diagonal (phase u) * plusGate m)

theorem tune_size (u : Cuts) (m : ℕ) :
    Size (tune u m) (2000010*(m+1)) :=
  (((mix_size m).seq (selector_size u m)).seq (mix_size m).adj).mono (by omega)

theorem tune_has (hu : u.Valid m) : Has (tune u m) (scalar u m) :=
  ((mix_has m).seq (selector_has hu)).seq (mix_has m).adj

theorem scalar_iso (u : Cuts) (m : ℕ) : IsIso (scalar u m) :=
  (adj_iso (plus_iso m)).mul ((selector_iso u m).mul (plus_iso m))

theorem scalar_entry (u : Cuts) (m : ℕ) : scalar u m 0 0 = u.val m := by
  have hs : star (sc m) = sc m := by simp [sc]
  have he (n : ℕ) [NeZero n] (z : Fin n) : ((ZMod.finEquiv n) z).val = z.val := by
    cases n
    · exact Fin.elim0 z
    · rfl
  rw [scalar,←Matrix.mul_assoc,Matrix.mul_apply,Cuts.val,meanPhase,Finset.mul_sum]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,mix_entry,hs,Nat.cast_pow,Nat.cast_ofNat]
  symm
  refine Fintype.sum_equiv (ZMod.finEquiv (2^m)).toEquiv _ _ fun i => ?_
  have h : phase u ((ZMod.finEquiv (2^m)) i) = fourPhase (2^m) u.a u.b u.c i :=
    congrArg _ (Fin.ext (he _ i))
  rw [←sc_mul]
  change _ = _ * phase u ((ZMod.finEquiv (2^m)) i) * _
  rw [h]
  ring

end Layer

end UnitaryQFT.Preprocessing.Wired
