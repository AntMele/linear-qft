import UnitaryQFT.Printer.Weight
import UnitaryQFT.Order.Pick

/-! The comparison code requests individual bits of a power of two by comparing indices. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
open BitPlans Wired.Order
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {u v w q t : S → ℕ} {o : ∀ i, Pos (A i) ≃ Fin (a i)} {z : ∀ i, Pos (B i) ≃ Fin (b i)}

theorem Map.resize (f : FastNat S q) (w : S → ℕ) :
    Map S (fun i => Wired.Order.resize (q i) (w i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).val < q (r i)) (hj.val.lt (f.pull l))
  · intro U x s h
    simp only [Wired.Order.resize,h,↓reduceDIte]
    exact ((hj.val.pull s).fin h).inr _
  · intro U x s h
    simp only [Wired.Order.resize,h,↓reduceDIte]
    exact (Fast.fixed U false).inl _

namespace Codes

theorem number (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (fn : FastNat S n) (fw : FastNat S w) :
    Codes S (fun i => Wired.Order.number (n i) (w i) (A i)) := constant A fw fn

theorem before (f : FastNat S q) : Codes S (fun i => Wired.Order.before (q i)) := by
  have y : Codes S (fun i => Code.read (widened (q i) (q i+1)) (wordOrder _)) := by
    unfold Codes Code.read
    exact Plans.fromRead (orderWord _) f.succ (Map.resize f _)
  unfold Wired.Order.before
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ _ (orderWord _) f.succ
  · apply Codes.plus _ _ f.succ
    · apply Codes.minus _ _ f.succ
      · apply Codes.pre y _ (orderWord _) f
        · exact fun _ _ _ => rfl
        · exact ⟨fun _ _ t => (t.inl _).inr _⟩
      · apply Codes.pre y _ (orderWord _) f
        · exact fun _ _ _ => rfl
        · exact ⟨fun _ _ t => (t.inr _).inr _⟩
    · unfold Codes Wired.Order.number Code.read
      apply Plans.fromRead (orderWord _) f.succ
      constructor
      intro T r l j hj
      simp only [Nat.testBit_two_pow]
      exact ((f.pull l).eq hj.val).bool.inl _
  · apply Codes.inv
    apply Codes.wire
    exact f.fin (fun _ => Nat.lt_succ_self _)

variable {f₁ f₂ : ∀ i, A i → Word (q i)}
  {l : ∀ i, Code (f₁ i) (g i)} {p : ∀ i, Code (f₂ i) (h i)}

theorem earlier (a : Codes S l) (b : Codes S p) (f : FastNat S q) :
    Codes S (fun i => Wired.Order.earlier (l i) (p i)) := by
  unfold Wired.Order.earlier
  apply Codes.weaken
  exact (a.both b).thenDo (before f) (orderFinSum f q) (f.add f)

theorem equal (a : Codes S l) (b : Codes S p) (f : FastNat S q) :
    Codes S (fun i => Wired.Order.equal (l i) (p i)) := by
  unfold Wired.Order.equal
  apply Codes.weaken
  apply Codes.same
  exact (a.minus b f).thenDo (isZero f) (orderWord _) f

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
