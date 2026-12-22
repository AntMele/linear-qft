import UnitaryQFT.Layer.Bound

/-! The three integer cutoffs computed for the overlap polynomial also specify the physical phase selector. -/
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

def which (u : Cuts) (x : Word m) : Series.Flag :=
  ((false,if decide (x.val < u.b) then !decide (x.val < u.a) else
    !decide (x.val < u.c)), !decide (x.val < u.b))

def flags (u : Cuts) (m : ℕ) :
    Code (which (m:=m) u) (200000*(m+1)) := by
  let f := ltConst m u.b
  let h := f.choose (ltConst m u.a).inv (ltConst m u.c).inv
  exact (((fixed false (Word m)).both h).both f.inv).weaken (by omega)

noncomputable def phase (u : Cuts) (x : Word m) :=
  fourPhase (2^m) u.a u.b u.c ⟨x.val,ZMod.val_lt x⟩

theorem flag_ok (hu : u.Valid m) (x : Word m) :
    Series.flagAmp (which u x) = phase u x := by
  by_cases ha : x.val < u.a
  · have hb := lt_of_lt_of_le ha hu.1
    simp [phase,fourPhase,which,ha,hb,Series.flagAmp,Encoding.sign]
  by_cases hb : x.val < u.b
  · simp [phase,fourPhase,which,ha,hb,Series.flagAmp,Encoding.sign]
  by_cases hc : x.val < u.c <;>
    simp [phase,fourPhase,which,ha,hb,hc,Series.flagAmp,Encoding.sign]

def selector (u : Cuts) (m : ℕ) :=
  (flags u m).plan.use Series.flagOrder Series.readFlag

theorem selector_size (u : Cuts) (m : ℕ) :
    Size (selector u m) (2000000*(m+1)) :=
  (Plan.use_size (flags u m).cost Series.readFlag_size Series.flagOrder).mono (by omega)

theorem selector_has (hu : u.Valid m) :
    Has (selector u m) (diagonal (phase u)) := by
  convert (flags u m).correct.diag Series.readFlag_has Series.flagOrder using 1
  apply congrArg diagonal
  funext x
  exact (flag_ok hu x).symm

theorem selector_iso (u : Cuts) (m : ℕ) :
    IsIso (diagonal (phase (m:=m) u)) :=
  diagonal_iso fun _ => fourPhase_unit _ _ _ _

end Layer

end UnitaryQFT.Preprocessing.Wired
