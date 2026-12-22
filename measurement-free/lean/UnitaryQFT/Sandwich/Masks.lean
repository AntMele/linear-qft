import UnitaryQFT.Sandwich.Mean

/-! The input and output diagonals multiply each entry of the middle matrix by the average of their product. The error of the middle circuit is incurred only once. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

variable {f v : A × B → ℂ} {X : Sq A}

noncomputable def masked (f v : A × B → ℂ) (X : Sq A) (i : B) : Sq A :=
  Matrix.of fun y x => v (y,i) * (X y x * f (x,i))

omit [Reg A] [Reg B] in
theorem mask_eq (f v : A × B → ℂ) (X : Sq A) :
    diagonal v * (onLeft X B * diagonal f) = multiplex (masked f v X) := by
  ext ⟨y,i⟩ ⟨x,j⟩
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,onLeft_apply]
  by_cases he : i = j <;> simp [multiplex,masked,he]

omit [Reg A] [Reg B] [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem average_entry (f v : A × B → ℂ) (X : Sq A) (y x : A) :
    expectation (masked f v X) y x =
      avg (fun i => f (x,i) * v (y,i)) * X y x := by
  rw [←Crossing.avg_last]
  apply congrArg avg
  funext i
  simp only [masked,Matrix.of_apply]
  ring

def runMasks (e : Pos B ≃ Fin b) (l : Circuit (A × B)) (a : Circuit A) (r : Circuit (A × B)) :=
  Payloads.averageOver e (seq (seq l (left a B)) r)

variable {l r' : Circuit (A × B)}
omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem run_size (e : Pos B ≃ Fin b) (hl : Size l m) (ha : Size a g) (hr : Size r' n) :
    Size (runMasks e l a r') (m+g+n+9*b) :=
  Payloads.over_size ((hl.seq (ha.left B)).seq hr) e

theorem run_close (e : Pos B ≃ Fin b) (hl : Inner.Approx l f ε) (hf : ∀ z, ‖f z‖ ≤ 1)
    (ha : Close a X δ) (hr : Has r' (diagonal v)) :
    Close (runMasks e l a r') (expectation (masked f v X)) (ε+δ) := by
  have hh := (of_diagonal hl).seq (ha.left B) (Taylor.mask_norm hf)
  have he := Banks.finish_exact hh hr
  rw [mask_eq] at he
  exact average_close he e

end Sandwich

end UnitaryQFT.Preprocessing.Wired
