import HexagonV2.Plug.Last

/-!
# Replacing all short transforms in the overlapping layer

The forward layer needs g double words and one unpaired word.
The inverse offset transforms use the same width as the unpaired word.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}

theorem word_correct {D : Device (ListWord (Fin g) q)}
    (h : D.implements (transform (Fin g) q) η) :
    D.implements (Overlap.parallel g (fourier (2^q))) η := by
  rw [qubit_fourier]
  exact h

def resize {M N : ℕ} [NeZero M] [NeZero N] (e : M=N) (D : Device (Words M g)) :
    Device (Words N g) := by subst N; exact D

theorem resize_correct {M N : ℕ} [NeZero M] [NeZero N] (e : M=N) {D : Device (Words M g)}
    (h : D.implements (Overlap.parallel g (fourier M)) η) :
    (resize e D).implements (Overlap.parallel g (fourier N)) η := by
  subst N; exact h

def layer (D : Device (ListWord (Fin g) (q*2))) (E : Device (ListWord (Fin g) q))
    (hg : 0 < g) : Device (Source (2^q) g) :=
  let W := resize (pow_mul 2 q 2) D
  (W.tensor (single E hg)).wire (output (2^q) g).symm (input (2^q) g)

theorem layer_correct {D : Device (ListWord (Fin g) (q*2))} {E : Device (ListWord (Fin g) q)}
    (hd : D.implements (transform (Fin g) (q*2)) η) (he : E.implements (transform (Fin g) q) η)
    (hg : 0 < g) :
    (layer D E hg).implements (circuit (2^q) g) (η+η) := by
  have hh : circuit (2^q) g = (localLayer (2^q) g).submatrix (output (2^q) g).symm
      (input (2^q) g) := by ext y x; exact circuit_entry _ _
  rw [hh]
  exact ((resize_correct (pow_mul 2 q 2) (word_correct hd)).tensor
    (single_correct he hg)).wire _ _

def offset (E : Device (ListWord (Fin g) q)) : Device (Source (2^q) g) :=
  E.right (ZMod ((2^q)^(g+1)))

theorem offset_correct {E : Device (ListWord (Fin g) q)}
    (he : E.implements (transform (Fin g) q) η) :
    (offset E).implements (Correction.forward (2^q) g) η := (word_correct he).right _

end HexagonV2.Plug
