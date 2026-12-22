import UnitaryQFT.Printer.SortRecords

/-! Generate the original row numbers, retain them through the inner circuit, and use them as keys for the final sort. -/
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

open UnitaryQFT.Encoding Batch Voting.Sort
variable {key : ∀ i, A i → Word (q i)} {read : ∀ i, Read (A i) (Word (q i))}
  {j : ∀ i, Fin (n i)}
variable {f : ∀ i, (Fin (n i) → A i) → Fin (n i) → B i} {l : ∀ i, Code (f i) (k i)}

theorem Codes.label (p : Order S o) (fa : FastNat S a) (fn : FastNat S n) (fu : FastNat S u) :
    Codes S (fun i => labelCode (o i) (n i) (u i)) := by
  unfold Codes labelCode Code.read
  apply Plans.fromRead (((orderWord u).join p fu).array (fu.add fa) n) (fn.mul (fu.add fa))
  constructor
  intro T r l j hj
  apply Fast.either hj.snd
  · intro U q s y t he
    simp only [he,Sum.elim_inl]
    exact ((hj.fst.val.pull s).digit t.val).bool.inl _
  · intro U q s y t he
    simp only [he,Sum.elim_inr]
    exact ((hj.fst.pull s).pair t).inr _

theorem Codes.retain (p : Order S o) (fa : FastNat S a) (d : Order S z) (fb : FastNat S b)
    (fn : FastNat S n) (fu : FastNat S u) (x : Codes S l) :
    Codes S (fun i => Wired.Order.retain (o i) (z i) (u i) (l i)) := by
  have E := (orderWord u).array fu n
  have W := fn.mul fu
  unfold Wired.Order.retain
  apply Codes.weaken
  apply Codes.map _ _ (E.join (d.array fb n) W) (W.add (fn.mul fb))
    (((orderWord u).join d fu).array (fu.add fb) n) (fn.mul (fu.add fb))
  · apply Codes.both
    · unfold Codes Code.read
      exact Plans.fromRead E W ⟨fun _ _ y => (y.fst.pair (y.snd.inl _)).inr _⟩
    · apply Codes.pre x _ (p.array fa n) (fn.mul fa)
      · exact fun _ _ _ => rfl
      · exact ⟨fun _ _ y => (y.fst.pair (y.snd.inr _)).inr _⟩
  · constructor
    intro T r h j hj
    apply Fast.inr
    apply Fast.either hj.snd
    · intro U q s y t he
      simp only [he,Sum.elim_inl]
      exact ((hj.fst.pull s).pair t).inl _
    · intro U q s y t he
      simp only [he,Sum.elim_inr]
      exact ((hj.fst.pull s).pair t).inr _

theorem Codes.route (p : Order S o) (fa : FastNat S a) (d : Order S z) (fb : FastNat S b)
    (hy : ∀ i, Reads (read i) (key i)) (t : Map S read) (fq : FastNat S q)
    (fu : FastNat S u) (su : Tiny S u) (hn : ∀ i, n i = 2^u i) (x : Codes S l) :
    Codes S (fun i => (Wired.Order.route (o i) (z i) (hy i) (u i) (hn i) (l i)).code) := by
  have fn : FastNat S n := by
    rw [show n = (fun i => 2^u i) from funext hn]
    exact (FastNat.const S 2).power fu su
  have P := (orderWord u).join p fu
  have D := (orderWord u).join d fu
  have F := fu.add fa
  have H := fu.add fb
  have Y := P.array (A:=fun i => Word (u i) × A i) F n
  have Z := D.array (A:=fun i => Word (u i) × B i) H n
  unfold Wired.Order.route
  apply Codes.weaken
  apply Codes.map _ _ Z (fn.mul H) (d.array fb n) (fn.mul fb)
  · exact fun _ _ _ => rfl
  · apply Codes.thenDo _ _ Z (fn.mul H)
    · apply Codes.thenDo _ (Codes.retain p fa d fb fn fu x) Y (fn.mul F)
      apply Codes.thenDo (Codes.label p fa fn fu) _ Y (fn.mul F)
      apply Codes.sort P F _ _ fq fu su hn
      · exact Map.access ⟨fun _ _ v => (v.inr _).inr _⟩ t
    · apply Codes.sort D H _ _ fu fu su hn
      · exact ⟨fun _ _ v => (v.inl _).inr _⟩
  · exact ⟨fun _ _ v => (v.fst.pair (v.snd.inr _)).inr _⟩
  · intro i; unfold priceFor mergePrice Wired.Order.price; ring_nf; omega

end UnitaryQFT.Preprocessing.Wired.Printer
