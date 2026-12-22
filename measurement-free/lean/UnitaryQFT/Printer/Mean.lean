import UnitaryQFT.Printer.Compare

/-! The two reflections shift the wire addresses by the input width. Amplification traverses the list a constant number of times. -/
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

open Amplifier

theorem jump {w : S → ℕ} (h : ∀ i, n i = m i+k i) (x : FastNat S w) (y : FastNat S k) :
    Map S (fun i => ⇑(skip (w i) (k i) (h i))) := by
  constructor
  intro T r t j hj
  apply Fast.branch (P:=fun i => (j i).val < w (r i)) (hj.val.lt (x.pull t))
  · intro U q l hl
    simp only [skip,Function.Embedding.coeFn_mk,hl]
    exact Fast.byValue (hj.pull l).val
  · intro U q l hl
    simp only [skip,Function.Embedding.coeFn_mk,hl]
    exact Fast.byValue ((hj.val.add (y.pull t)).pull l)

theorem Lists.reflection (x : FastNat S m) (y : FastNat S a) (v : Bool) :
    Lists S (fun i => 440*a i+64) (fun i => reflectList (m i) (a i) v) := by
  unfold reflectList Amplifier.above
  exact (Lists.compare y (Fast.constant S true) (Fast.constant S v)
    (Map.const (fun _ => ℕ) (Fast.constant S false))).relocate
    (jump _ (FastNat.const S 0) x)

theorem Lists.triple {gs : ∀ i, List (Gate (m i+a i))} (u : Lists S g gs)
    (x : FastNat S m) (y : FastNat S a) :
    Lists S (fun i => 9*g i+880*a i+128) (fun i => Amplifier.triple (m i) (a i) (gs i)) := by
  have v : Lists S g (fun i => more (a i+1) (gs i)) :=
    u.relocate (Map.here _ (fun _ _ => rfl))
  exact ((((v.append (Lists.reflection x y false)).append v.backwards).append
    (Lists.reflection x y true)).append v).mono (by intro i; omega)

namespace Generates
theorem amplify (t : Generates S g c) (u : Order S e) (fm : FastNat S m) :
    Generates S (fun i => 9*g i+880*(c i).aux+128)
      (fun i => Wired.amplifyList (e i) (c i)) := by
  unfold Wired.amplifyList regroup
  apply Generates.literal u fm (t.aux.add (t.aux.add (FastNat.const S 1)))
  exact ((t.compile u fm).triple fm t.aux).relocate (Map.here _ (fun _ _ => rfl))

theorem mix (u : FastNat S m) : Generates S m (fun i => Wired.mix (m i)) := by
  unfold Wired.mix spread
  apply Generates.literal (orderWord m) u (FastNat.const S 0)
  exact (Lists.range u).map ⟨fun _ _ j => j.hadamard⟩

theorem mean {c : ∀ i, Circuit (A i × Word (m i))} (t : Generates S g c) (fm : FastNat S m) :
    Generates S (fun i => g i+9*m i) (fun i => Wired.mean (m i) (c i)) :=
  ((((mix fm).right A).around t).hide (orderWord m) fm).mono (by intro i; omega)

theorem half (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))] :
    Generates S (fun _ => 4) (fun i => Wired.half (A i)) :=
  (((mix (FastNat.const S 2)).right A).hide (orderWord _) (FastNat.const S 2)).mono
    (fun _ => by decide)

theorem boost (t : Generates S g c) (u : Order S e) (fm : FastNat S m)
    (z : ∀ i, (c i).aux ≤ g i) :
    Generates S (fun i => 891*(4+g i)+129) (fun i => Wired.boost (e i) (c i)) := by
  apply (((half S A).seq t).amplify u fm).mono
  intro i
  have := z i
  change 9*(4+g i)+880*(2+(c i).aux)+128 ≤ _
  omega

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
