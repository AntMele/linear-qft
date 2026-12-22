import UnitaryQFT.Printer.Comparison
import UnitaryQFT.Order.Halves

/-! Selecting and joining records. Each read is computed from its position in the output. -/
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

namespace Codes

theorem assemble {f : ∀ i, A i → B i}
    {l : ∀ i j, Code (fun x => atBit (f i x) j) (n i)}
    (e : Order S z) (fb : FastNat S b) (fn : FastNat S n)
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, Pos (B (r i))}, Fast T j →
      Codes T (fun i => l (r i) (j i))) :
    Codes S (fun i => Wired.Order.assemble (z i) (l i)) := by
  unfold Wired.Order.assemble
  apply Codes.weaken
  apply Codes.same
  apply Codes.map _ _ (Indexing.fin fb).flags fb e fb
  · apply Codes.vector (Indexing.fin fb) fn
    intro T r l j hj
    exact step l (e.back.on l hj)
  · exact ⟨fun s _ t => ((e.go.on s t).pair (Fast.trivial _)).inr _⟩

theorem pick (u : Order S o) (fa : FastNat S a) :
    Codes S (fun i => pickCode (o i)) := by
  unfold pickCode
  apply Codes.weaken
  apply Codes.assemble u fa (.const S 221)
  intro T r l j hj
  apply Codes.same
  apply Codes.choose
  · exact Codes.wire ((Fast.trivial T).inl _)
  · exact Codes.wire ((hj.inl _).inr _)
  · exact Codes.wire ((hj.inr _).inr _)

theorem select {f₁ f₂ : ∀ i, A i → B i} {f₃ : ∀ i, A i → Bool}
    {l : ∀ i, Code (f₁ i) (g i)} {p : ∀ i, Code (f₂ i) (h i)} {s : ∀ i, Code (f₃ i) (k i)}
    (e : Order S z) (fb : FastNat S b) (c : Codes S s) (x : Codes S l) (y : Codes S p) :
    Codes S (fun i => selectBy (z i) (s i) (l i) (p i)) := by
  unfold selectBy
  apply Codes.weaken
  exact (c.both (x.both y)).thenDo (Codes.pick e fb)
    ((orderBool S).join (e.join e fb) (.const S 1)) ((FastNat.const S 1).add (fb.add fb))

end Codes

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Order.array (p : Order S o) (fa : FastNat S a) (n : S → ℕ) :
    Order S (fun i => Wired.Order.arr (o i) (n i)) :=
  (Order.refl S _).arr p fa

theorem Codes.shuffle {f : ∀ i, Fin (n i) → Fin (k i)} (p : Order S o)
    (fa : FastNat S a) (fn : FastNat S n) (y : Map S f) :
    Codes S (fun i => Wired.Order.shuffle (o i) (f i)) := by
  unfold Codes Wired.Order.shuffle Code.read
  exact Plans.fromRead (p.array fa n) (fn.mul fa) ⟨fun l _ t => ((y.on l t.fst).pair t.snd).inr _⟩

theorem Codes.splice (p : Order S o) (fa : FastNat S a) (fn : FastNat S n) :
    Codes S (fun i => spliceCode (o i) (n i)) := by
  unfold Codes spliceCode Code.read
  apply Plans.fromRead (p.array fa _) ((fn.add fn).mul fa)
  constructor
  intro T r l j hj
  apply Fast.inr
  apply Fast.either ((orderFinSum fn n).back.on l hj.fst)
  · intro U q s y t he
    simp only [he,Sum.elim_inl]
    exact (t.pair (hj.snd.pull s)).inl _
  · intro U q s y t he
    simp only [he,Sum.elim_inr]
    exact (t.pair (hj.snd.pull s)).inr _

theorem Codes.halves {f₁ f₂ : ∀ i, (Fin (n i) → A i) → Fin (n i) → A i}
    {l : ∀ i, Code (f₁ i) (g i)} {t : ∀ i, Code (f₂ i) (h i)}
    (p : Order S o) (fa : FastNat S a) (fn : FastNat S n) (x : Codes S l) (y : Codes S t) :
    Codes S (fun i => Wired.Order.halves (o i) (l i) (t i)) := by
  have E := p.array fa n
  have W := fn.mul fa
  unfold Wired.Order.halves
  apply Codes.weaken
  apply Codes.thenDo _ (Codes.splice p fa fn) (E.join E W) (W.add W)
  apply Codes.both
  · apply Codes.thenDo _ x E W
    apply Codes.shuffle p fa fn
    exact ⟨fun _ _ z => Fast.byValue z.val⟩
  · apply Codes.thenDo _ y E W
    apply Codes.shuffle p fa fn
    exact ⟨fun s _ z => Fast.byValue ((fn.pull s).add z.val)⟩

end UnitaryQFT.Preprocessing.Wired.Printer
