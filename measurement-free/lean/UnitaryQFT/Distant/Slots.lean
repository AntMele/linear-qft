import UnitaryQFT.Distant.Fits
import UnitaryQFT.Distant.Cut

/-! Exactly the first k distant slots are live when the distinguished group has multiplicity k. Their label choices are independent and the remaining slots average to one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


open Sampling

abbrev Tickets (p : ℕ) := Tags (globalSlots p) p
def useFirst (k : ℕ) (z : Tags m p) : Control m p :=
  (fun i => decide (i.val < k),z)

theorem used (h : k ≤ m) (z : Tags m p) : Probes.active (useFirst k z) = k := by
  let f := fun _ : Fin m => (1:ℕ)
  simpa only [Probes.active,useFirst,decide_eq_true_eq,f,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using Slot.active_sum h f

theorem independence (h : k ≤ m) (u : Label p → ℂ) :
    avg (fun z : Tags m p => ∏ i, if i.val < k then u (z i) else 1) = avg u ^ k := by
  rw [Lottery.avg_prod (X:=fun _ : Fin m => Label p)
    (fun i x => if i.val < k then u x else 1)]
  have he (i : Fin m) : avg (fun x => if i.val < k then u x else 1) =
      if i.val < k then avg u else 1 := by
    by_cases hi : i.val < k <;> simp only [hi,if_true,if_false,avg_constant]
  simp_rw [he]
  rw [Tiles.active_prod h (fun _ => avg u)]
  simp

noncomputable def evaluate (k : ℕ) (X Y : Streams) (t : Tickets p) :=
  let v := useFirst k t
  let w := Window.globalPart p
  w.test true (streams (ViewBits.pack (2^p) X)) v *
    w.test false (streams (ViewBits.pack (2^p) Y)) v / (2:ℂ)^debit v

theorem experiment (h : k ≤ globalSlots p) (X Y : Streams) :
    avg (evaluate (p:=p) k X Y) =
      (longSum p (Dyadic.wordWidth p) X Y)^k / (2:ℂ)^(labelCost p*k) := by
  let f := (Window.globalPart p).effect (streams (ViewBits.pack (2^p) X))
    (streams (ViewBits.pack (2^p) Y))
  have he : evaluate (p:=p) k X Y =
      fun z => ∏ i, if i.val < k then f (z i) else 1 := by
    funext z
    dsimp only [evaluate]
    rw [Window.effect_eq]
    simp only [Window.sample,useFirst,decide_eq_true_eq,f]
  rw [he,independence h,avg,label_card,Nat.cast_pow,Nat.cast_ofNat,div_pow,←pow_mul]
  rw [show ∑ x, f x = longSum p (Dyadic.wordWidth p) X Y from ViewBits.entire X Y]

open BitPlans BitPlans.Code Order Routing
def flagsCode (m p : ℕ) :
    Code (fun z : Word p × Tags m p => useFirst z.1.val z.2)
      (400000*(m+1)*(p+1)) := by
  let v := Wires.root (Word p × Tags m p)
  let a := fun i : Fin m => (v.fst.project (wordOrder p) (leConst p i.val)).inv
  let b := Code.gather (Index.fin _) boolOrder a
  refine ((b.both (v.snd.read (arr (labelPins p) m))).same ?_).weaken
    (by simp only [Index.fin];ring_nf;omega)
  intro z
  exact Prod.ext (funext fun i => Bool.eq_iff_iff.mpr (by simp [v,Wires.root,Wires.fst,useFirst])) rfl

end Distant

end UnitaryQFT.Preprocessing.Wired
