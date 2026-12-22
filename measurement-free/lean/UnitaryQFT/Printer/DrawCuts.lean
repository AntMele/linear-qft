import UnitaryQFT.Printer.PointTest
import UnitaryQFT.Printer.LayerSeed

/-! The short multipliers use two triples of cutoffs computed from the same dyadic approximation. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}

theorem FastNat.fractional (fp : FastNat S p) (fk : FastNat S k) (fh : FastNat S h)
    (fb : FastNat S b) : FastNat S (fun i => Strips.fractional (p i) (k i) (h i) (b i)) :=
  (((((FastNat.const S 2).mul ((FastNat.const S 128).mul fp)).add
    (fk.add fh)).add (.const S 2)).succ).sub (fk.add fb)

structure ShortData (S : Frame) (p k h b : S → ℕ) : Prop where
  fraction : FastNat S (fun i => fractional (p i) (k i) (h i) (b i))
  width : FastNat S b
  first : CutAccess S (fun i => cuts (prepare (k i+h i) (p i)).out.main
    (fractional (p i) (k i) (h i) (b i)))
  second : CutAccess S (fun i => cuts (prepare (k i+h i) (p i)).out.main
    (fractional (p i) (k i) (h i) (b i)+(b i-1)))

theorem ShortData.pull (v : ShortData S p k h b) (e : Along T S r) :
    ShortData T (p ∘ r) (k ∘ r) (h ∘ r) (b ∘ r) :=
  ⟨v.fraction.pull e,v.width.pull e,v.first.pull e,v.second.pull e⟩

namespace Blocks

theorem dyadic {z : S → Calibration.Gaussian} (A : S → Type) [∀ i, Reg (A i)]
    [∀ i, Key (Pos (A i))] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (v : CutAccess S (fun i => cuts (z i) (w i))) (fw : FastNat S w)
    (hv : ∀ i, ‖(z i).val (w i)‖ ≤ 1/4) :
    Blocks S (fun i => Drawing.dyadic (A i) (z i) (w i) (hv i)) := by
  let L := fw.add (.const S 2)
  exact (((v.tune L).right A).hide (orderWord _) L).mono (by intro i; omega)

variable {q : ∀ i, Strips.Ready (p i) (k i) (h i) (b i) D₀}

theorem baseBlock (v : ShortData S p k h b) (A : S → Type) [∀ i, Reg (A i)]
    [∀ i, Key (Pos (A i))] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Blocks S (fun i => Drawing.baseBlock (q i) (A i)) := by
  unfold Drawing.baseBlock
  apply Blocks.bound
  apply dyadic _ v.first v.fraction

theorem twiceBlock (v : ShortData S p k h b) (A : S → Type) [∀ i, Reg (A i)]
    [∀ i, Key (Pos (A i))] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Blocks S (fun i => Drawing.twiceBlock (q i) (A i)) := by
  unfold Drawing.twiceBlock
  apply Blocks.bound
  apply Blocks.same
  apply dyadic _ v.second (v.fraction.add (v.width.sub (.const S 1)))

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
