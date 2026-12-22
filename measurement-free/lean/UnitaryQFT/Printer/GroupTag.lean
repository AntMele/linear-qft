import UnitaryQFT.Printer.BinaryPlan
import UnitaryQFT.Pivots.Group

/-! The first active group has one of three tags. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}
open Pivots Encoding.Sparse
variable {M : ∀ i, Matrix (J i) (I i) ℤ} {j₀ : S → Fin 3}


namespace Codes

theorem present (e : Indexing S u) (h : Fast S j₀) :
    Codes S (fun i => Pivots.present (u i) (j₀ i)) := by
  unfold Pivots.present
  apply Codes.weaken
  apply Codes.same
  apply Codes.inv
  apply Codes.noneSet ((indexBool S).prod e) (.const S 6)
  intro T r l j hj
  apply Codes.wire
  exact ((h.pull l).pair hj).pair (.trivial T)

private theorem tagOfEq {k : Fin 3} (h : ∀ i, j₀ i = k) (p : Codes S (fun _ => Pivots.tag k)) :
    Codes S (fun i => Pivots.tag (j₀ i)) := by
  rw [show j₀ = fun _ => k from funext h]
  exact p

theorem tag (h : Fast S j₀) : Codes S (fun i => Pivots.tag (j₀ i)) := by
  apply Codes.branch (P:=fun i => (j₀ i).val = 0) (h.val.eq (.const S 0))
  · intro T r l h
    have H : ∀ i, j₀ (r i) = 0 := fun i => Fin.ext (h i)
    apply tagOfEq (k:=0) H
    unfold Pivots.tag
    apply Codes.same
    apply Codes.weaken
    apply Codes.wire
    exact (Fast.trivial T).inl _
    rintro _ ⟨(_|_),(_|_)⟩ <;> rfl
  intro T r l h₀
  apply Codes.branch (P:=fun i => (j₀ (r i)).val = 1) ((h.pull l).val.eq (.const T 1))
  · intro U v p h
    have H : ∀ i, j₀ (r (v i)) = 1 := fun i => Fin.ext (h i)
    apply tagOfEq (k:=1) H
    unfold Pivots.tag
    apply Codes.same
    apply Codes.weaken
    apply Codes.meet
    · apply Codes.inv; apply Codes.wire; exact (Fast.trivial U).inl _
    apply Codes.wire; exact (Fast.trivial U).inr _
    rintro _ ⟨(_|_),(_|_)⟩ <;> rfl
  intro U v p h
  have H : ∀ i, j₀ (r (v i)) = 2 := fun i => by have := h₀ (v i); specialize h i; omega
  apply tagOfEq (k:=2) H
  unfold Pivots.tag
  apply Codes.same
  apply Codes.weaken
  apply Codes.meet
  · apply Codes.inv; apply Codes.wire; exact (Fast.trivial U).inl _
  apply Codes.inv; apply Codes.wire; exact (Fast.trivial U).inr _
  rintro _ ⟨(_|_),(_|_)⟩ <;> rfl

theorem encodeTag (e : Indexing S u) (h : Fast S j₀) :
    Codes S (fun i => Pivots.encodeTag (u i) (j₀ i)) := by
  unfold Pivots.encodeTag
  apply Codes.same
  apply Codes.weaken
  exact ((present e (.constant S 0)).both (present e (.constant S 1))).thenDo
    (tag h) (orderTwo S) (.const S 2)

theorem groupCode (e : Indexing S u) :
    Codes S (fun i => Pivots.groupCode (u i)) := by
  unfold Pivots.groupCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.vector (Indexing.fin (.const S 3)) ((FastNat.const S 141000).mul e.count.succ)
  intro T r l j hj
  exact encodeTag (e.pull l) hj

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
