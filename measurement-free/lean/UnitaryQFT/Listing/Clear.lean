import UnitaryQFT.Listing.Spread
import UnitaryQFT.Listing.Reverse
import UnitaryQFT.Circuit.Padding

/-! The surplus high output bits of the padded QFT are in the plus
state. Clear them on their actual wires, leaving the data untouched. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {s t w : ℕ}

def upper (s t w : ℕ) : Fin t ↪ Fin (s+t+w) where
  toFun i := ⟨s+i.val,by omega⟩
  inj' _ _ he := Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (s+t+w)) he))

def clear (s t w : ℕ) : List (Gate (s+t+w)) :=
  (Binary.backwards (spread t)).map (Gate.relocate (upper s t w))

theorem clear_length (s t w : ℕ) : (clear s t w).length ≤ 7*t := by
  rw [clear,List.length_map]
  simpa only [spread_length] using Binary.backwards_size (spread t)

noncomputable def above (w : ℕ) (x : Word s) (y : State t) :=
  line w (packOut s t (x,(bitsEquiv t).symm y))

theorem above_reads (w : ℕ) (x : Word s) : OnWires (upper s t w) (above w x) := by
  constructor
  · intro y i
    change line w _ ⟨s+i.val,_⟩ = _
    simp only [line, if_pos (show s+i.val < s+t by omega)]
    rw [LinearQFT.Assembly.bit_out,bit_high_join _ _ (by omega),
      Nat.add_sub_cancel_left,← bitsEquiv_apply _ i,Equiv.apply_symm_apply]
  · intro y z i hi
    have hu : i.val < s ∨ s+t ≤ i.val := by
      by_contra! h
      apply hi ⟨i.val-s,by omega⟩
      exact Fin.ext (Nat.add_sub_of_le h.1)
    unfold above line
    rcases hu with h|h
    · simp [LinearQFT.Assembly.bit_out,bit_low _ _ h]
    · simp [show ¬i.val < s+t by omega]

theorem clear_matrix (s t w : ℕ) :
    run (clear s t w) * move (line w ∘ packOut s t) =
    move (line w ∘ packOut s t) * onRight (Word s) (plusGate t)ᴴ := by
  ext i ⟨x,y⟩
  have hh := congrArg (fun M => M i (bitsEquiv t y)) ((above_reads w x).backward (spread t))
  dsimp only at hh
  rw [move_col] at hh ⊢
  have he (z : Word t) : above w x (bitsEquiv t z) = line w (packOut s t (x,z)) := by
    simp [above]
  rw [he] at hh
  rw [clear,Function.comp_apply,hh]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onRight_apply, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  symm
  apply Fintype.sum_equiv (bitsEquiv t)
  intro z
  simp only [move,Matrix.of_apply,Function.comp_apply,he,conjTranspose_apply,plusGate,submatrix_apply]

end UnitaryQFT.Preprocessing.Listing
