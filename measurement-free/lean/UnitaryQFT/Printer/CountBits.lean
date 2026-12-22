import UnitaryQFT.Printer.CodecRoute
import UnitaryQFT.Printer.ShortWord

/-! The update reads a shifted bit or the supplied low bit. All other record fields keep their addresses. -/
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


theorem Map.increment (p : S → ℕ) {b : S → Bool} (fb : Fast S b) :
    Map S (fun i => incPins (p i) (b i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).val = 0) (hj.val.eq (.const T 0))
  · intro U v w hw
    simp only [incPins,hw]
    exact (fb.pull (l.comp w)).inl _
  intro U v w hw
  simp only [incPins,hw]
  exact (Fast.byValue ((hj.val.pull w).sub (.const U 1))).inr _

theorem Packed.update {z : ∀ i, Read (Word (p i)) (Word (p i))}
    {f : ∀ i, Word (p i) → Word (p i)} (y : Packed S l)
    (fm : FastNat S m) (fp : FastNat S p) (e : Map S z) (v : ∀ i, Reads (z i) (f i)) :
    Codes S (fun i => Replicate.updatePins (m i) (v i) (l i)) := by
  unfold Replicate.updatePins Codes Code.read
  apply Plans.fromRead ((Order.refl _ _).arr ((orderWord p).join y.order fp) (fp.add y.width))
    (fm.mul (fp.add y.width))
  constructor
  intro T r w j hj
  apply Fast.either hj.snd
  · intro U u b k hk he
    simp only [he]
    apply Fast.either (e.on (w.comp b) hk)
    · intro V t v k' hk' he'
      simp only [he',Sum.map_inl]
      exact hk'.inl _
    intro V t v k' hk' he'
    simp only [he',Sum.map_inr]
    exact (((hj.fst.pull (b.comp v)).pair (hk'.inl _)).inr _).inr _
  intro U u b k hk he
  simp only [he]
  exact (((hj.fst.pull b).pair (hk.inr _)).inr _).inr _

variable {j : ∀ i, Fin (m i)}

theorem Codes.atLeast (hj : Fast S j) (fp : FastNat S p) :
    Codes S (fun i => Replicate.atLeast (A:=A i) (p i) (j i)) := by
  unfold Replicate.atLeast
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · apply Codes.wire; exact (hj.pair (.trivial _)).inl _
  apply Codes.inv
  apply Codes.pre (ltConst fp (.const S 2)) _ (orderWord p) fp
  exact ⟨fun l _ h => (((hj.pull l).pair (h.inl _)).inr _).inr _⟩

theorem Codes.lowPin (hj : Fast S j) (hp : ∀ i, 0 < p i) :
    Codes S (fun i => Replicate.lowPin (A:=A i) (p i) (j i)) := by
  unfold Replicate.lowPin Codes
  simp only [hp,↓reduceDIte]
  unfold Code.read
  apply Plans.fromRead (orderBool S) (.const S 1)
  have Z : Fast S (fun i => (⟨0,hp i⟩ : Fin (p i))) := .byValue (.const S 0)
  exact Map.const _ (((hj.pair (Z.inl _)).inr _).inr _)

end UnitaryQFT.Preprocessing.Wired.Printer
