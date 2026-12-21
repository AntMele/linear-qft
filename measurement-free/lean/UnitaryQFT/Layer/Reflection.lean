import UnitaryQFT.Layer.Phases

/-! Reflect the work word of each subword separately, retaining the relative minus sign in the amplification. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Amplifier (reflectUnit)

def mirror (s b : ℕ) (v : Bool) :=
  right (Wired.compare b true v (fun _ => false)) (Word s)

theorem mirror_size (s b : ℕ) (v : Bool) : Size (mirror s b v) (441*b+65) :=
  (compare_size ..).right _

theorem mirror_has (s b : ℕ) (v : Bool) : Has (mirror s b v) (reflectUnit s b v) := by
  rw [←Amplifier.reflect_eq]
  have h := compare_has true v (s:=b) (t:=0) (fun _ => false) (by positivity)
    (by intro i _;simp)
  convert h.right (Word s) using 1
  apply congrArg (onRight (Word s))
  apply congrArg diagonal
  funext x
  simp [Amplifier.initial,ZMod.val_eq_zero]

theorem mirror_iso (s b : ℕ) (v : Bool) : IsIso (reflectUnit s b v) := by
  rw [←Amplifier.reflect_eq]
  apply IsIso.onRight
  apply diagonal_iso
  intro x
  unfold Amplifier.sign
  split <;> simp

variable {v : Circuit (Fin r → Word s × Word b)} {M : Sq (Word s × Word b)}

def liftBatch (v : Circuit (Fin r → Word s × Word b)) :=
  seq v (seq (repeatAt r (mirror s b false)) (seq (adj v)
    (seq (repeatAt r (mirror s b true)) v)))

theorem lift_size (hv : Size v g) :
    Size (liftBatch v) (9*g+2*(r*(441*b+65))) :=
  (hv.seq ((repeat_size (mirror_size ..) r).seq (hv.adj.seq
    ((repeat_size (mirror_size ..) r).seq hv)))).mono (by omega)

theorem lift_close (hv : Close v (copies r M) d) (hi : IsIso M) :
    Close (liftBatch v) (copies r (amplify (init (Word s) (0:Word b)) M)) (3*d) := by
  have ha := step (exact_rows (mirror_has s b true) r) hv (mirror_iso _ _ _)
  have hc := step (reverse hv) ha (adj_iso hi)
  have he := step (exact_rows (mirror_has s b false) r) hc (mirror_iso _ _ _)
  have ht := step hv he hi
  simp only [Amplifier.reflectUnit,if_true,Bool.false_eq_true,if_false,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc,zero_add] at ht
  rw [show (3:ℝ)*d = d+(d+d) by ring, amplify]
  simp only [Matrix.mul_assoc]
  exact ht

end Layer

end UnitaryQFT.Preprocessing.Wired
