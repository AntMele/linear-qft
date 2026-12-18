import LinearQFT.Circuit.Readout

/-! The phase at step k uses just the k outcomes already recorded. -/

noncomputable section
namespace LinearQFT.Circuit
open Inject Factory Meter Matrix

variable {p P k : ℕ}

theorem prefix_agree (s t : Word p) (k : Fin p)
    (h : ∀ j : Fin p, j.val < k.val → bit s j = bit t j) :
    s.val % 2^k.val = t.val % 2^k.val := by
  rw [← binary_prefix, ← binary_prefix]
  apply Finset.sum_congr rfl
  intro i hi
  have he := h ⟨i, (Finset.mem_range.mp hi).trans k.isLt⟩ (Finset.mem_range.mp hi)
  change s.val.testBit i = t.val.testBit i at he
  rw [digit_if, digit_if, he]

theorem angle_cost (hk : k+1 ≤ P) (r : ℕ) :
    Gates P (phaseGate (-lowAngle k r)) 1 0 := by
  apply (Gates.phase (-(r : Word (k+1))) hk).congr
  simp only [rotation, phaseGate, χ_neg, χ_nat, turn, phase_neg, lowAngle]

def fourierRead (hp : p ≤ P) : Readout P (meterRows p) 2 where
  wire := Fin.revPerm
  time i := i.val
  gate t i := hadamard * phaseGate (-lowAngle i.val (t.val % 2^i.val))
  cost t i := Gates.H.mul (angle_cost (i.isLt.trans_le hp) _)
  causal t s i h := by rw [prefix_agree t s i h]
  row t x := rfl

def checkRead (hp : p ≤ P) (h : ℕ) : Readout P (readAll p h) 2 :=
  ((fourierRead hp).right (Word p)).array h

end LinearQFT.Circuit
