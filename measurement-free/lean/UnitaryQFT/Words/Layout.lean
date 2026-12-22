import UnitaryQFT.Words.Shuffle

/-! The high input register becomes the low output register in one Fourier step. We implement this permutation by wiring both halves in the two different orders. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}


def inputPins (a b : ℕ) : Pos (Word a × Word b) ≃ Pos (Word (a+b)) :=
  (Equiv.sumComm (Fin a) (Fin b)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm b a)))

def outputPins (a b : ℕ) : Pos (Word a × Word b) ≃ Pos (Word (a+b)) :=
  finSumFinEquiv

theorem input_bits (x : Word a × Word b) (i : Pos (Word a × Word b)) :
    atBit (joinEquiv a b x) (inputPins a b i) = atBit x i := by
  rcases x with ⟨x,y⟩
  rcases i with i|i
  · change (joinWord x y).val.testBit (b + i.val) = x.val.testBit i.val
    rw [add_comm b i.val,←Nat.testBit_div_two_pow,join_high]
  · change (joinWord x y).val.testBit i.val = y.val.testBit i.val
    have h := Nat.testBit_mod_two_pow (joinWord x y).val b i.val
    rw [join_low,decide_eq_true i.isLt,Bool.true_and] at h
    exact h.symm

theorem output_bits (x : Word a × Word b) (i : Pos (Word a × Word b)) :
    atBit (Blocks.packOut a b x) (outputPins a b i) = atBit x i := by
  rcases x with ⟨x,y⟩
  rcases i with i|i
  · change (Blocks.packOut a b (x,y)).val.testBit i.val = x.val.testBit i.val
    rw [Blocks.out_val,←join_val]
    exact input_bits (y,x) (.inr i)
  · change (Blocks.packOut a b (x,y)).val.testBit (a + i.val) = y.val.testBit i.val
    rw [Blocks.out_val,←join_val]
    exact input_bits (y,x) (.inl i)

noncomputable def reorder (a b : ℕ) : Equiv.Perm (Word (a+b)) :=
  (joinEquiv a b).symm.trans (Blocks.packOut a b)

def transfer (e f : Pos (Word a × Word b) ≃ Pos (Word (a+b))) :
    Read (Word (a+b)) (Word (a+b)) := fun i => Sum.inr (e (f.symm i))

def reversePair (a b : ℕ) :=
  shuffle (wordOrder (a+b)) (transfer (inputPins a b) (outputPins a b))
    (transfer (outputPins a b) (inputPins a b))

theorem reversePair_ok (a b : ℕ) : Has (reversePair a b) (perm (reorder a b)) := by
  rw [←move_perm]
  refine shuffle_ok _ ?_ ?_ (reorder a b).left_inv
  · intro x i
    obtain ⟨j,rfl⟩ := (outputPins a b).surjective i
    change atBit (Blocks.packOut a b ((joinEquiv a b).symm x)) _ =
      atBit x (inputPins a b ((outputPins a b).symm _))
    rw [output_bits,Equiv.symm_apply_apply,←input_bits _ j,Equiv.apply_symm_apply]
  · intro x i
    obtain ⟨j,rfl⟩ := (inputPins a b).surjective i
    change atBit (joinEquiv a b ((Blocks.packOut a b).symm x)) _ =
      atBit x (outputPins a b ((inputPins a b).symm _))
    rw [input_bits,Equiv.symm_apply_apply,←output_bits _ j,Equiv.apply_symm_apply]

theorem reorder_eq (X : Sq (Word a × Word b)) :
    perm (reorder a b) * X.submatrix (joinEquiv a b).symm (joinEquiv a b).symm =
      X.submatrix (Blocks.packOut a b).symm (joinEquiv a b).symm := by
  ext i j
  simp [perm_mul, reorder]

end Words

end UnitaryQFT.Preprocessing.Wired
