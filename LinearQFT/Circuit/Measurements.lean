import LinearQFT.Circuit.Operations

/-! Reading one register of a pair, with the other register left intact. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Inject Factory Resource

def measureLeft {A : Type} [Fintype A] [DecidableEq A] (V : Sq A) (B : Type)
    [Fintype B] [DecidableEq B] : Process (A × B) B :=
  ⟨A, fun o => (readLeft A B).K o * onLeft V B⟩

namespace Program
variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {P g : ℕ}

theorem left_read (B : Type) [Reg B] [Fintype B] [DecidableEq B] {V : Sq A}
    (h : Readout P V g) :
    Program P (measureLeft V B) ((g+1)*width A) (width B + width A) 0 := by
  refine ((read B h).view (Wiring.refl B) (Wiring.comm A B)).rename (Equiv.refl A) ?_
  intro o
  ext i ⟨x,y⟩
  change ((readLeft A B).K o * onLeft V B) i (x,y) =
    ((readRight B A).K o * onRight B V) i (y,x)
  rw [readLeft_mul, readRight_mul, onRight_apply, onLeft_apply]

theorem discard (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
    [DecidableEq B] : Program P (readRight A B) (width B) (width A + width B) 0 := by
  have hc := read A (Readout.computational P B)
  rw [zero_add, one_mul] at hc
  refine hc.rename (Equiv.refl B) ?_
  intro o
  change (readRight A B).K o = (readRight A B).K o * onRight A (1 : Sq B)
  rw [onRight_one, Matrix.mul_one]

theorem discard_left (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
    [DecidableEq B] : Program P (readLeft A B) (width A) (width B + width A) 0 := by
  refine ((discard B A).view (Wiring.refl B) (Wiring.comm A B)).rename (Equiv.refl A) ?_
  intro o
  ext i ⟨x,y⟩
  change (readLeft A B).K o i (x,y) = (readRight B A).K o i (y,x)
  simp [readLeft, readRight, and_comm]

theorem transfer_cost {p : ℕ} (h3 : 3 ≤ P) (hp : p ≤ P) :
    Program P (transfer p) (48*p+1) (2*p+1) 0 := by
  have hc := left_read (Word p) (fourierRead hp)
  have he (t : Word p) : Program P (Process.single (perm (shiftBack t)))
      (45*p+1) (width (Word p) + (p+1)) 0 := coherent (shift_cost h3 (-t))
  exact (hc.post (V := fun t => perm (shiftBack t)) he).mono
    (by simp only [width_word]; omega) (by simp only [width_word]; omega) le_rfl

end Program
end LinearQFT.Circuit
