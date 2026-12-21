import UnitaryQFT.Synthesis.LabelWords
import UnitaryQFT.Encoding.Batch

/-! Appendix I. To erase a label, compute the estimate from the
Fourier register, XOR it into the label, and undo the computation.
We charge for the final permutation that puts the Fourier register first. -/

noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT LinearQFT.Circuit Matrix Finset

def stageIn (A B : Type) : ((A × A) × B) ≃ ((A × B) × A) where
  toFun z := ((z.1.2,z.2),z.1.1)
  invFun z := ((z.2,z.1.1),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stageOut (A B : Type) : ((A × A) × B) ≃ ((A × B) × A) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stageIn_wire (A B : Type) [Reg A] [Reg B] : Wiring (stageIn A B) := by
  rintro ((i|i)|i)
  · exact ⟨Sum.inl (Sum.inr i),fun _ => rfl⟩
  · exact ⟨Sum.inr i,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inl i),fun _ => rfl⟩

theorem stageOut_wire (A B : Type) [Reg A] [Reg B] : Wiring (stageOut A B) := by
  rintro ((i|i)|i)
  · exact ⟨Sum.inl (Sum.inl i),fun _ => rfl⟩
  · exact ⟨Sum.inr i,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),fun _ => rfl⟩

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]

theorem stage_cost {g : ℕ} {U : Sq (A × B)} {f : B → A}
    (hU : Gates 3 U g g) (hf : Projection f) :
    Compiles (zeroBlock (init (A × A) (zeros B))
      (((onLeft U A)ᴴ * move (Encoding.write (fun z : A × B => f z.2)) * onLeft U A).submatrix
        (stageOut A B) (stageIn A B))) (2*g+10*width A+5*width B) := by
  have hc : Gates 3 (move (Encoding.write (fun z : A × B => f z.2))) (width A) 0 := by
    have h := copy_subset (P := 3) (hf.comp (Projection.snd (A := A))) univ
    rw [card_univ] at h
    exact h
  have hu := hU.left A
  have h := routed ((hu.adjoint.mul hc).mul hu)
  have hg := (h.wire (stageOut_wire A B) (stageIn_wire A B)).gates
  exact (Compiles.of_gate hg).hide.mono (by simp only [width_prod]; omega)

end UnitaryQFT.Twirl
