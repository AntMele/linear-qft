import UnitaryQFT.Encoding.Decoder

/-! Only two computed bits control the sign and rejection. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y I B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg I] [Fintype I] [DecidableEq I] [Reg B] [Fintype B] [DecidableEq B]
  {c g a m : ℕ}

def writeEquiv (f : I → Y) : Equiv.Perm (I × Y) where
  toFun := write f
  invFun := write f
  left_inv := write_involutive f
  right_inv := write_involutive f

theorem computed_mux {f : I → Y} (hf : Computes f c) {U : Y → Sq X}
    (hu : Gates 3 (multiplex U) g a) :
    Gates 3 (multiplex (fun i => U (f i))) (g+2*c+3*width Y) (a+c+2*width Y) := by
  let v : X × I → Y := fun x => f x.2
  have hw : Reversible 3 (write v) (width Y+c) (width Y+c) :=
    copy_compute (hf.pre Projection.snd)
  have he : Gates 3 (perm (writeEquiv v)) (width Y+c) (width Y+c) :=
    hw.permute (fun _ => rfl)
  have hh := (hu.left I).view (Wiring.swapLast X I Y)
  refine (Gates.clean ((he.mul hh).mul he) ?_).mono (by omega) (by omega)
  rw [zero_move]
  ext ⟨⟨x,i⟩,y⟩ ⟨z,j⟩
  rw [move_col,← move_perm (writeEquiv v),move_col,move_perm,LinearQFT.perm_mul]
  change onLeft (multiplex U) I ((x,xorSubset univ y (f i)),i)
    ((z,xorSubset univ (zeros Y) (f j)),j) = _
  rw [xorSubset_zero,onLeft_apply]
  rw [Matrix.mul_apply,Finset.sum_eq_single (x,i)]
  rotate_left
  · intro b _ hb
    simp [move,Ne.symm hb]
  · simp
  by_cases h : i = j
  · subst j
    have hh' : xorSubset univ y (f i) = f i ↔ y = zeros Y := by
      constructor
      · intro hz
        exact congrArg Prod.snd ((writeEquiv f).injective
          (show writeEquiv f (i,y) = writeEquiv f (i,zeros Y) by
            change write f _ = write f _
            rw [write_zero]
            exact Prod.ext rfl hz))
      · rintro rfl; exact xorSubset_zero _
    simp [multiplex,move,ite_mul,hh']
  · simp [multiplex,move,h]

end UnitaryQFT.Encoding
