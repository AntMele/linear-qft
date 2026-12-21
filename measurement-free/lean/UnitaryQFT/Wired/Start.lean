import UnitaryQFT.Wired.Mean
import UnitaryQFT.Calibration.Axes

/-! The same list supplies the classical table and the diagonal circuit. We copy the two operands and leave all higher wires at zero before applying the supplied list. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Exact
variable {n s : ℕ}

def wordOrder (n : ℕ) : Pos (Word n) ≃ Fin n := Equiv.refl _

def bothOrder (s : ℕ) : Pos (Shift s) ≃ Fin (s+s) := finSumFinEquiv

def bitOrder (n : ℕ) : Pos (State n) ≃ Fin n := Equiv.prodPUnit _

theorem config_state (n : ℕ) : config (bitOrder n) 0 = id := by
  funext x i
  exact (initial_holds (bitOrder n) 0).read x (i,())

def rawWires (s n : ℕ) : Read (Shift s) (State n) :=
  fun i => if h : i.1.val < s then .inr (.inl ⟨i.1.val,h⟩) else
    if h' : i.1.val < 2*s then .inr (.inr ⟨i.1.val-s,by omega⟩) else .inl false

theorem raw_reads (s n : ℕ) :
    Reads (rawWires s n) (fun z => Seed.pairBits n z.1 z.2) := by
  rintro ⟨x,y⟩ ⟨i,⟨⟩⟩
  change Seed.pairBits n x y i = _
  unfold rawWires Seed.pairBits
  split_ifs <;> rfl

def raw (s : ℕ) (gs : List (Gate n)) : Circuit (Shift s) :=
  pullList (bitOrder n) (rawWires s n) (literal (a:=0) (bitOrder n) gs)

theorem raw_size (s : ℕ) (gs : List (Gate n)) :
    Size (raw s gs) (gs.length+49*n) :=
  (pullList_size (literal_size (a:=0) (bitOrder n) gs) _ (rawWires s n)).mono (by omega)

theorem raw_has (s : ℕ) (gs : List (Gate n)) :
    Has (raw s gs) (Calibration.matrix (value (Seed.raw s gs) gs.length)) := by
  rw [Seed.raw_correct]
  have h := literal_has (a:=0) (bitOrder n) gs
  rw [config_state] at h
  exact pullList_has h _ (raw_reads s n)

end UnitaryQFT.Preprocessing.Wired
