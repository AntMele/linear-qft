import UnitaryQFT.Layer.Tune
import UnitaryQFT.Layer.Average
import UnitaryQFT.Layer.Reflection

/-! Generate one batch of subword Fourier transforms. The scalar that remains is exactly the one computed in the calibration table. -/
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

open Shifts

open Calibration BitPlans BitPlans.Code
variable {m j : ℕ} {u : Cuts}


variable (gs : List (Gate (s+w+a)))


variable {v : Circuit (Batch.Input (Fin r) s)}


def transform (v : Circuit (Batch.Input (Fin r) s)) (u : Cuts) (m : ℕ) :=
  let work := w+(a+m)
  let c := average v (tuned gs u m)
  let t := rowView c (packing (Word s) (wordOrder work) (bothOrder s))
  rowHide (liftBatch t) (wordOrder (work+(s+s)))

def expense (g r s w a m l : ℕ) :=
  9*(8*g+r*(l + 2000010*(m+1)+172*s+2)) +
    2*(r*(441*(w+(a+m)+(s+s))+65)) + r*(w+(a+m)+(s+s))

theorem transform_size (hv : Size v g) (u : Cuts) (m : ℕ) :
    Size (transform gs v u m) (expense g r s w a m gs.length) := by
  let l := packing (Word s) (wordOrder (w+(a+m))) (bothOrder s)
  have hc := (average_size hv (tuned_size gs u m)).view (B:=Fin r → Word s × Word (w+(a+m)+(s+s)))
    (Equiv.prodCongr (Equiv.refl (Fin r)) l)
  exact ((lift_size hc).view _).hide _

theorem transform_close (hv : Close v (productLayer s r) d) (hu : u.Valid m) :
    Close (transform gs v u m)
      (gamma (u.val m * overlap (Calibration.Fourier.core gs))^r • copies r (qft s)) (6*d) := by
  let M := target gs u m
  let l := wordOrder (w+(a+m))
  let t := bothOrder s
  have h := pack_close l t (average_close hv (tuned_has gs hu) (target_iso gs u m))
  let Y := coherent (Taylor.sandwich (full s) M)
  have hy : IsIso Y := by
    have hm := (mix_gates s).right (Word s × Word (w+(a+m)))
    exact (hm.adjoint.iso.mul (multiplex_iso (Taylor.sandwich_iso _ (target_iso gs u m)))).mul hm.iso
  have hi : IsIso (packed Y l t) := hy.coords (reshape (Word s) l t) (reshape (Word s) l t)
  have hh := rowHide_has (lift_close h hi) (wordOrder _)
  have he : zeroBlock (init (Word s) (0 : Word (w+(a+m)+(s+s))))
      (packed Y l t) = (u.val m * overlap (Calibration.Fourier.core gs)) • qft s := by
    rw [←zeros_word,block,one_block,target_block,overlap_smul]
  change Close _ (copies r (zeroBlock _ (amplify _ (packed Y l t)))) _ at hh
  rw [zeros_word,amplify_cubic (init_iso _) hi,he] at hh
  change Close _ (copies r (cubic ((u.val m * overlap (Calibration.Fourier.core gs)) • qft s))) _ at hh
  rw [scalar_image (qft_iso _),copies_smul] at hh
  convert hh using 1
  ring

end Layer

end UnitaryQFT.Preprocessing.Wired
