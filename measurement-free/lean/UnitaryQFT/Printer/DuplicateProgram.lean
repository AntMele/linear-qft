import UnitaryQFT.Printer.DuplicateTree

/-! The replication tree has logarithmic height in the number of copies. -/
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


theorem FastNat.capacitySlots (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Select.slots (p i)) :=
  ((fp.two tp).div fp).succ

theorem FastNat.duplicateHeight (fj : FastNat S J) (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Replicate.height (J i) (p i)) :=
  (FastNat.const S 2).clog (fj.mul (fp.capacitySlots tp))

theorem Tiny.duplicateHeight (tj : Tiny S J) (tp : Tiny S p) :
    Tiny S (fun i => Replicate.height (J i) (p i)) :=
  (tj.add tp.inc).le (fun i => height_le (J i) (p i))

theorem Packed.replicate (y : Packed S l) (q : HasGraph S c.net.reader)
    (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p) (fj : FastNat S J) (tj : Tiny S J)
    (hp : ∀ i, 0 < p i) (hj : ∀ i, 0 < J i) (hm : ∀ i, m i ≤ J i*Select.slots (p i))
    (ha : ∀ i, a i ≤ L i*p i) :
    Codes S (fun i => Replicate.generate (l i) c (hp i) (hj i) (hm i) (ha i)) := by
  unfold Replicate.generate
  apply Codes.weaken
  exact y.produce (c:=c) q fm fp hp (fj.duplicateHeight fp tp) (tj.duplicateHeight tp)

end UnitaryQFT.Preprocessing.Wired.Printer
