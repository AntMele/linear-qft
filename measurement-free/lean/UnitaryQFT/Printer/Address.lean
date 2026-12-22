import UnitaryQFT.Printer.Plans
import UnitaryQFT.Logic.Slot

/-! Fixed permutations of register fields and insertion of an indexed slot. -/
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

variable {I J L : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (L i)]

theorem orderAssoc (S : Frame) (X Y Z : S → Type) [∀ i, Key (X i)] [∀ i, Key (Y i)]
    [∀ i, Key (Z i)] : Order S (fun i => Equiv.sumAssoc (X i) (Y i) (Z i)) := by
  constructor
  · constructor
    intro T r l j hj
    apply hj.either
    · intro U q z x hx he
      simp only [he]
      apply hx.either
      · intro V t w y hy ht
        simp only [ht,Equiv.sumAssoc_apply_inl_inl]
        exact hy.inl _
      · intro V t w y hy ht
        simp only [ht,Equiv.sumAssoc_apply_inl_inr]
        exact (hy.inl _).inr _
    · intro U q z x hx he
      simp only [he,Equiv.sumAssoc_apply_inr]
      exact (hx.inr _).inr _
  · constructor
    intro T r l j hj
    apply hj.either
    · intro U q z x hx he
      simp only [he]
      exact (hx.inl _).inl _
    · intro U q z x hx he
      simp only [he]
      apply hx.either
      · intro V t w y hy ht
        simp only [ht]
        exact (hy.inr _).inl _
      · intro V t w y hy ht
        simp only [ht]
        exact hy.inr _

theorem Generates.slot {z : ∀ i, Circuit (A i × B i)} {j : ∀ i, I i} (u : Generates S g z)
    (w : Fast S j) :
    Generates S g (fun i => Wired.slot (j i) (z i)) := by
  unfold Wired.slot
  apply Generates.view (u.left _)
  unfold slotW
  apply Map.thenMap (orderAssoc S _ _ _).go
  apply Map.sum (Map.refl S _)
  unfold reinsert
  exact ((Map.const _ w).pair (Map.refl S _)).elim
    ⟨fun _ _ h => h.fst.subtype.pair h.snd⟩

theorem Map.access {w : ∀ i, Read (A i) (B i)} {z : ∀ i, Read (B i) (D i)}
    (u : Map S w) (t : Map S z) : Map S (fun i => Wired.access (w i) (z i)) :=
  t.thenMap ((Map.inl S _ _).elim u)

theorem Map.array {w : ∀ i, I i → Read (A i) (B i)}
    (u : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, I (r i)}, Fast T j →
      Map T (fun i => w (r i) (j i))) : Map S (fun i => arrayRead (w i)) :=
  ⟨fun t _ h => (u t h.fst).app h.snd⟩

end UnitaryQFT.Preprocessing.Wired.Printer
