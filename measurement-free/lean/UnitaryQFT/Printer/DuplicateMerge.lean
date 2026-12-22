import UnitaryQFT.Printer.DuplicateStep

/-! Joining adjacent arrays requires a comparison with the length of the first array. -/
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


theorem Map.joinPins (fm : FastNat S m) (n : S → ℕ) (X : S → Type) [∀ i, Key (X i)] :
    Map S (fun i => Replicate.joinPins (m i) (n i) (X i)) := by
  constructor
  intro T r l j hj
  apply Fast.either hj
  · intro U v w k hk he
    simp only [Replicate.joinPins,he]
    apply Fast.either ((orderFinSum fm n).back.on (l.comp w) hk.fst)
    · intro V t u a ha hc
      simp only [hc, Sum.elim_inl]
      exact (((ha.pair (hk.snd.pull u)).inl _).inl _).inr _
    intro V t u a ha hc
    simp only [hc,Sum.elim_inr]
    exact (((ha.pair (hk.snd.pull u)).inl _).inr _).inr _
  intro U v w k hk he
  simp only [Replicate.joinPins,he]
  apply Fast.either ((orderFinSum fm n).back.on (l.comp w) hk.fst)
  · intro V t u a ha hc
    simp only [hc,Sum.elim_inl]
    exact (((ha.pair (hk.snd.pull u)).inr _).inl _).inr _
  intro V t u a ha hc
  simp only [hc,Sum.elim_inr]
  exact (((ha.pair (hk.snd.pull u)).inr _).inr _).inr _

namespace Packed

theorem reveal (y : Packed S l) (fn : FastNat S n) (fp : FastNat S p) :
    Codes S (fun i => Replicate.reveal (l i) (n i) (p i)) := by
  let V := y.pitch fn fp
  let Z := y.pinOrder fn fp
  unfold Replicate.reveal
  apply Codes.weaken
  exact ((y.twiceCode fn fp false).both (y.twiceCode fn fp true)).map
    (Map.joinPins fn n (fun i => Fin (p i) ⊕ Pos (A i))) (Z.join Z V) (V.add V)
    (y.pinOrder (fn.add fn) fp) (y.pitch (fn.add fn) fp) (fun i => append_read _ _ _)

theorem merge (y : Packed S l) (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) :
    Codes S (fun i => Replicate.mergeStep (l i) (m i) (n i) (p i)) := by
  unfold Replicate.mergeStep Codes Code.read
  exact Plans.fromRead (y.pinOrder (fm.add fn) fp) (y.pitch (fm.add fn) fp)
    (Map.joinPins fm n (fun i => Fin (p i) ⊕ Pos (A i)))

theorem connect (y : Packed S l) (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p)
    (hp : ∀ i, 0 < p i) :
    Codes S (fun i => Replicate.connect (l i) (m i) (n i) (p i)) := by
  let V := y.pitch fm fp
  unfold Replicate.connect
  apply Codes.weaken
  apply Codes.thenDo _ (y.merge fm (fn.add fn) fp)
    ((y.pinOrder fm fp).join (y.pinOrder (fn.add fn) fp) V) (V.add (y.pitch (fn.add fn) fp))
  apply Codes.both
  · apply Codes.pre (y.odd fm fp hp) _ (y.pinOrder fm fp) V
    · exact fun _ _ _ => rfl
    sum_addresses
  apply Codes.pre (y.reveal fn fp) _ (y.pinOrder fn fp) (y.pitch fn fp)
  · exact fun _ _ _ => rfl
  sum_addresses

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
