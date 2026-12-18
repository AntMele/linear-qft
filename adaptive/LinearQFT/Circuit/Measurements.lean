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

/-- Three bitwise XORs exchange the two physical words. -/
theorem word_swap {p : ℕ} : Gates P (perm (Equiv.prodComm (Word p) (Word p))) (3*p) 0 := by
  have hc := projected_copy (P := P) (Projection.self (Word p))
  have hs := (hc.seq (hc.view (Wiring.comm _ _))).seq hc
  apply (hs.mono (by omega) le_rfl).permute
  rintro ⟨x,y⟩
  apply Prod.ext <;> apply bit_ext <;> intro i <;>
    simp only [Equiv.prodComm_apply,Equiv.prodComm_symm, Prod.swap_prod_mk,xorSubset_bit,
      Finset.mem_univ,if_true] <;> cases atBit x i <;> cases atBit y i <;> rfl

/-- Swap before measuring the old data. This leaves the Fourier output
on the original input wires, even when the next block still has to be
processed. The workspace register is measured and can be reset. -/
theorem swap_read {p : ℕ} (hV : p ≤ P) :
    Program P (measureLeft (meterRows p) (Word p)) (6*p) (2*p) 0 := by
  have hc := (coherent (word_swap (P := P) (p := p))).pre (read (Word p) (fourierRead hV))
  refine (hc.rename (Equiv.refl (Word p)) ?_).mono (by rw [width_word]; omega)
    (by simp only [width_word,width_prod]; omega) le_rfl
  intro o
  ext i ⟨x,y⟩
  change ((readLeft (Word p) (Word p)).K o * onLeft (meterRows p) (Word p)) i (x,y) =
    (((readRight (Word p) (Word p)).K o * onRight (Word p) (meterRows p)) *
      perm (Equiv.prodComm (Word p) (Word p))) i (x,y)
  rw [← move_perm,move_col,readLeft_mul,readRight_mul,onLeft_apply,onRight_apply]
  rfl

theorem transfer_cost {p : ℕ} (h3 : 3 ≤ P) (hp : p ≤ P) :
    Program P (transfer p) (51*p+1) (2*p+1) 0 := by
  have hc := swap_read hp
  have he (t : Word p) : Program P (Process.single (perm (shiftBack t)))
      (45*p+1) (width (Word p) + (p+1)) 0 := coherent (shift_cost h3 (-t))
  exact (hc.post (V := fun t => perm (shiftBack t)) he).mono
    (by omega) (by simp only [width_word]; omega) le_rfl

end Program
end LinearQFT.Circuit
