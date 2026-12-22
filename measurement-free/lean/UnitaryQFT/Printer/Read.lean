import UnitaryQFT.Printer.Bits

/-! Copying b bits costs one pass through their destination indices, including the destinations that are filled with constant bits. -/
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
variable {j : ∀ i, Pos (B i)} {v : ∀ i, Bool ⊕ Pos (A i)}
  {y₁ : ∀ i, Read (A i) (B i)} {l : ∀ i, List (Pos (B i))}

theorem Fast.test {z : S → Bool} (a : Fast S z) :
    Test S (fun i => z i = true) := by
  have h (x : Bool) : decide (x = true) = x := by cases x <;> rfl
  simpa only [Test,h] using a.bool

theorem Generates.putBit (a : Fast S j) (b : Fast S v) :
    Generates S (fun _ => 6) (fun i => Wired.putBit (A:=A i) (B:=B i) (j i) (v i)) := by
  apply Generates.either b
  · intro T r h z hz he
    simp only [he]
    apply Generates.branch hz.test
    · intro U q t ht
      simp only [ht,Wired.putBit]
      exact Generates.flipAt (A:=fun i => A (r (q i)) × B (r (q i)))
        ((a.pull (h.comp t)).inr _)
    · intro U q t ht
      have hh (i : U) : z (q i) = false := Bool.eq_false_iff.mpr (ht i)
      simp only [hh,Wired.putBit]
      exact (Generates.empty U (fun i => A (r (q i)) × B (r (q i)))).mono (by simp)
  · intro T r h z hz he
    simp only [he,Wired.putBit]
    apply Generates.mono (g:=fun _ => 1) _ (by simp)
    exact Generates.toggle (A:=fun i => A (r i) × B (r i))
      (hz.inl _) ((a.pull h).inr _) _

theorem natural_putBit {A B : Type} [Reg A] [Reg B] (j : Pos B) (v : Bool ⊕ Pos A) :
    Natural (Wired.putBit (A:=A) (B:=B) j v) := by
  intro n m p q w t
  rcases v with ((_|_)|l) <;>
    simp only [Wired.putBit,Wired.flipAt,Wired.toggle,Amplifier.notGate,Control.powT,
      List.map_append,List.map_replicate,List.map_cons,List.map_nil,Gate.relocate,t.data]

theorem Generates.put (a : Map S y₁) (b : Lists S g l) :
    Generates S (fun i => g i*6) (fun i => Wired.put (y₁ i) (l i)) := by
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n m p q w t
    dsimp only [Wired.put]
    apply map_chunks
    intro j
    exact natural_putBit (A:=A i) (B:=B i) j _ (t.take _)
  · intro T r h n p hp
    dsimp only [Wired.put]
    apply (b.pull h).flatMap (FastNat.const T 6)
    intro U q t j hj
    have hu := Generates.putBit (A:=fun i => A (r (q i))) (B:=fun i => B (r (q i)))
      hj (a.on (h.comp t) hj)
    apply hu.emit (Along.id U)
    apply Placed.take
    exact hp.pull t

theorem Generates.copy {v : ∀ i, Pos (B i) ≃ Fin (b i)} (u : Order S v)
    (t : FastNat S b) (a : Map S y₁) :
    Generates S (fun i => 6*b i) (fun i => Wired.copy (v i) (y₁ i)) :=
  (Generates.put a ((Lists.range t).map u.back)).mono (fun _ => (mul_comm ..).le)

end UnitaryQFT.Preprocessing.Wired.Printer
