import UnitaryQFT.PiTable.Time
import UnitaryQFT.Digits.Verified
import UnitaryQFT.Routing.Read

/-! The hth fractional digit of the shared table has weight 2^(-h-1), with h starting at zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Circle

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}

open Calibration Select


open scoped Real

def cell (h : Word p) : Digits.Cell p := (false,0,(false,false),h)
def table (p : ℕ) : Digits.Data :=
  ⟨⟨fun _ => ⟨0,0⟩,0⟩,⟨(PiTable.compute p).out,0⟩⟩

def digit (h : Word p) := Digits.magnitude (PiTable.compute p).out (2^p) h.val

theorem at_cell (h : Word p) :
    Digits.target (table p) p (cell h) = digit h := by
  simp [Digits.target,Digits.intended,cell,table,Digits.present,Digits.coordinate,digit]

noncomputable def value (p : ℕ) : ℝ := ((PiTable.compute p).out:ℝ) / 2^(2^p)

theorem weighted (p : ℕ) :
    (∑ h : Word p, if digit h then (1:ℂ)/2^(h.val+1) else 0) = (value p:ℂ) := by
  have he := Digits.digits (PiTable.fits p) (le_refl _)
  rw [←Series.Parts.word_sum (Digits.piece _ _)] at he
  unfold value
  push_cast
  exact he

theorem error (p : ℕ) : 0 ≤ value p ∧ value p ≤ π/4 ∧ π/4 - value p ≤ 2/2^(2^p) := by
  unfold value
  have hv := PiTable.result p
  exact ⟨by positivity,hv.1,by linarith⟩

def asCells (z : Fin m → Word p) : Digits.Requests m p := cell ∘ z

def loadCode (m p : ℕ) :
    Code (asCells (m:=m) (p:=p)) (6*(m*(1+(p+(2+p))))) := by
  let r : Read (Fin m → Word p) (Digits.Requests m p) := fun j =>
    match j.2 with
    | .inr (.inr (.inr i)) => .inr (j.1,i)
    | _ => .inl false
  refine Code.read (r:=r) ?_ (arr (Digits.cellOrder p) m)
  rintro z ⟨i,(_|j|j|j)⟩
  · rfl
  · change bit (0:Word p) j.val = false
    simp [bit]
  · rcases j with _|_ <;> rfl
  · rfl

end Circle

end UnitaryQFT.Preprocessing.Wired
