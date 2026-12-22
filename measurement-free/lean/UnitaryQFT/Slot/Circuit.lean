import UnitaryQFT.Slot.Charge
import UnitaryQFT.Sampling.Calibration
import UnitaryQFT.Series.Circuit

/-! A coherent average over the samples gives the inverse factor on every data basis state. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {f : Reader K p}
open Series (Flag readFlag readFlag_size readFlag_has)

@[inline] def runFlag (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (m : ℕ) (hb : Budget p K) (c : Code f n) :
    Code (fun z : A × Sampling.Draw K p => label m f z.2)
      (7*drawWidth K p+flagCost K p n) :=
  (verified m hb c).pre (u:=@Prod.snd A (Sampling.Draw K p))
    (r:=fun j => .inr (.inr j)) (fun _ _ => rfl) (drawOrder K p)

@[inline] def once (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (m : ℕ) (hb : Budget p K) (c : Code f n) :=
  Payloads.averageOver (drawOrder K p) ((runFlag A m hb c).plan.use Series.flagOrder readFlag)

theorem once_has (m : ℕ) (hb : Budget p K) (c : Code f n) (hf : Correct t s f) :
    Has (once A m hb c)
      (diagonal fun _ => avg (trial t s m (K:=K) (p:=p))) := by
  have hh := Payloads.over_has ((runFlag A m hb c).correct.diag readFlag_has Series.flagOrder)
    (drawOrder K p)
  have he : Fintype.card (Sampling.Draw K p) = 2^drawWidth K p :=
    (Fintype.card_congr (word (drawOrder K p))).trans (card_word _)
  convert hh using 1
  congr 1
  funext x
  simp only [Sampling.avg,he,Nat.cast_pow,Nat.cast_ofNat,label_ok hf hb]

theorem once_size (m : ℕ) (hb : Budget p K) (hp : 4 ≤ p) (c : Code f n) (hn : n ≤ v*2^p) :
    Size (once A m hb c) ((9*v+10000000000)*2^p) := by
  refine (Payloads.over_size (Plan.use_size (runFlag A m hb c).cost
    readFlag_size Series.flagOrder) (drawOrder K p)).mono ?_
  have h := flag_bound hb hp hn
  have hd := draw_bound hb
  have hpos : 0 < 2^p := by positivity
  simp only [Nat.add_mul, Nat.mul_assoc] at h ⊢
  omega

end Slot

end UnitaryQFT.Preprocessing.Wired
