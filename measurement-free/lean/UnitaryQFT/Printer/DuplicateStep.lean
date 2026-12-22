import UnitaryQFT.Printer.CountBits

/-! Each halving or doubling step updates the count and copies the other fields in parallel. -/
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


namespace Packed

theorem down (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) :
    Codes S (fun i => downCode (l i) (m i) (p i)) := by
  unfold downCode
  apply Codes.weaken
  apply Codes.both _ (y.update fm fp (Map.window fp p (.const S 1)) (fun i => pairs_read (p i)))
  apply Codes.vector (Indexing.fin fm) ((FastNat.const S 35000).mul fp.succ)
  intro T r h j hj
  exact Codes.atLeast hj (fp.pull h)

theorem odd (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) (hp : ∀ i, 0 < p i) :
    Codes S (fun i => oddCode (l i) (m i) (p i)) := by
  unfold oddCode
  apply Codes.weaken
  apply Codes.both _ (y.update fm fp
    ((Map.window fp p (.const S 1)).access (Map.increment p (.fixed S false)))
    (fun i => (inc_read (p i) false).comp (pairs_read (p i))))
  apply Codes.vector (Indexing.fin fm) (.const S 51)
  intro T r h j hj
  apply Codes.meet _ (Codes.lowPin hj (fun i => hp (r i)))
  apply Codes.wire
  exact (hj.pair (.trivial T)).inl _

theorem twiceCode (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) (b : Bool) :
    Codes S (fun i => Replicate.twiceCode (l i) (m i) (p i) b) := by
  unfold Replicate.twiceCode
  apply Codes.weaken
  apply Codes.both _ (y.update fm fp (Map.increment p (.fixed S b)) (fun i => inc_read (p i) b))
  unfold Codes Code.read
  apply Plans.fromRead (Indexing.fin fm).flags fm
  exact ⟨fun _ _ h => (h.inl _).inr _⟩

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
