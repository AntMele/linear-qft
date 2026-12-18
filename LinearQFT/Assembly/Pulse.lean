import LinearQFT.Assembly.Wires
import LinearQFT.Circuit.Inverse
import LinearQFT.Scaling.Length

/-!
The instruction alphabet. A trace includes the supplied measurement
results and random bits, for checking a complete adaptive branch. A phase
is written as two natural numbers, the exponent p and the numerator z of
the turn z / 2^p. In particular it is not given as a complex matrix.
-/

namespace LinearQFT.Assembly
open Circuit

inductive Pulse
  | H (i : Wire)
  | X (i : Wire)
  | rotate (i : Wire) (p z : ℕ)
  | cx (i j : Wire)
  | reset (i : Wire)
  | read (i : Wire) (b : Bool)
  | coin (b : Bool)
deriving DecidableEq, Repr

abbrev Tape := List Pulse

def turn (i : Wire) {p : ℕ} (z : Word p) : Pulse := .rotate i p z.val

def Pulse.back : Pulse → Pulse
  | .rotate i p z => .rotate i p ((2^p - z) % 2^p)
  | g => g

def Pulse.direct : Pulse → Bool
  | .reset _ | .coin _ | .read .. => false
  | _ => true

def Pulse.precision : Pulse → ℕ
  | .rotate _ p _ => p
  | _ => 0

def Pulse.fits (S : Set Wire) : Pulse → Prop
  | .cx i j => i ∈ S ∧ j ∈ S ∧ i ≠ j
  | .H i | .X i | .reset i | .read i _ => i ∈ S
  | .rotate i p z => i ∈ S ∧ z < 2^p
  | .coin _ => True

def undo (t : Tape) := t.reverse.map Pulse.back
def UnitaryTape (t : Tape) : Prop := ∀ g ∈ t, g.direct = true
def Fits (S : Set Wire) (t : Tape) : Prop := ∀ g ∈ t, g.fits S
def Precision (P : ℕ) (t : Tape) : Prop := ∀ g ∈ t, g.precision ≤ P

def Good {A : Type} [Reg A] (S : Set Wire) (x : Frame A) :=
  Function.Injective x ∧ ∀ i, x i ∉ S

theorem turn_back (i : Wire) {p : ℕ} (z : Word p) : (turn i z).back = turn i (-z) := by
  have hh : ((↑(2^p - z.val : ℕ)) : Word p) = -z := by
    rw [Nat.cast_sub (ZMod.val_lt _).le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
  rw [turn,Pulse.back,turn, ← ZMod.val_natCast, hh]

@[simp] theorem undo_nil : undo [] = [] := rfl
@[simp] theorem undo_cons (g : Pulse) (t : Tape) :
    undo (g::t) = undo t ++ [g.back] := by simp [undo]
@[simp] theorem undo_append (t u : Tape) : undo (t ++ u) = undo u ++ undo t := by simp [undo]
@[simp] theorem undo_length (t : Tape) : (undo t).length = t.length := by simp [undo]

@[simp] theorem unitary_append (t u : Tape) :
    UnitaryTape (t ++ u) ↔ UnitaryTape t ∧ UnitaryTape u := by
  simp only [UnitaryTape,List.mem_append]
  grind

@[simp] theorem fits_append (S : Set Wire) (t u : Tape) :
    Fits S (t ++ u) ↔ Fits S t ∧ Fits S u := by
  simp only [Fits,List.mem_append]
  grind

@[simp] theorem precision_append (P : ℕ) (t u : Tape) :
    Precision P (t ++ u) ↔ Precision P t ∧ Precision P u := by
  simp only [Precision,List.mem_append]
  grind

theorem Fits.mono {S T : Set Wire} {t : Tape} (h : Fits S t) (hst : S ⊆ T) : Fits T t := by
  intro g hg
  have hh := h g hg
  cases g <;> simp only [Pulse.fits] at * <;> first
  | exact hh
  | exact hst hh
  | exact ⟨hst hh.1,hst hh.2.1,hh.2.2⟩
  | exact ⟨hst hh.1, hh.2⟩

end LinearQFT.Assembly
