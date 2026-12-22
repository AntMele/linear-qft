import UnitaryQFT.Printer.Generate

/-! The compiler follows only the position asked for. A permutation or an unused spectator register therefore does not cause a scan of all its wires. -/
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

theorem Map.inl (S : Frame) (A B : S → Type) [∀ i, Key (A i)] [∀ i, Key (B i)] :
    Map S (fun i => (Sum.inl : A i → A i ⊕ B i)) := ⟨fun _ _ h => h.inl _⟩

theorem Map.inr (S : Frame) (A B : S → Type) [∀ i, Key (A i)] [∀ i, Key (B i)] :
    Map S (fun i => (Sum.inr : B i → A i ⊕ B i)) := ⟨fun _ _ h => h.inr _⟩

theorem Map.flipSum (S : Frame) (A B : S → Type) [∀ i, Key (A i)] [∀ i, Key (B i)] :
    Map S (fun i => ⇑(Equiv.sumComm (A i) (B i))) := by
  constructor
  intro T r h z hz
  apply hz.either
  · intro U q k w hw he
    simp only [he]
    exact hw.inr _
  · intro U q k w hw he
    simp only [he]
    exact hw.inl _

namespace Generates

theorem view {e : ∀ i, Pos (A i) ≃ Pos (B i)}
    (z : Generates S g c) (u : Map S (fun i => ⇑(e i))) :
    Generates S g (fun i => Wired.view (c i) (e i)) := by
  refine ⟨z.aux,?_,?_⟩
  · intro i n m p q w t
    exact z.natural i (t.rename (e i))
  · intro T r t n p hp
    exact z.emit t (hp.rename (w:=fun i => e (r i)) (u.pull t))

theorem left (v : Generates S g c) (B : S → Type) [∀ i, Reg (B i)]
    [∀ i, Key (Pos (B i))] : Generates S g (fun i => Wired.left (c i) (B i)) := by
  refine ⟨v.aux,?_,?_⟩
  · intro i n m p q w t
    exact v.natural i t.left
  · intro T r t n p hp
    exact v.emit t hp.left

theorem right (v : Generates S g c) (B : S → Type) [∀ i, Reg (B i)]
    [∀ i, Key (Pos (B i))] : Generates S g (fun i => Wired.right (c i) (B i)) :=
  by
    unfold Wired.right
    apply Generates.view (v.left B)
    exact Map.flipSum S (fun i => Pos (A i)) (fun i => Pos (B i))

theorem hide {z : ∀ i, Circuit (A i × B i)} {w : ∀ i, Pos (B i) ≃ Fin (b i)}
    (v : Generates S g z) (u : Order S w) (t : FastNat S b) :
    Generates S g (fun i => Wired.hide (w i) (z i)) := by
  refine ⟨v.aux.add t,?_,?_⟩
  · intro i n m p q f h
    exact v.natural i (h.extend (w i))
  · intro T r h n p hp
    exact v.emit h (hp.extend (w:=fun i => w (r i)) (v.aux.pull h) (u.go.pull h))

theorem reserve (v : Generates S g c) (t : FastNat S b) (hb : ∀ i, (c i).aux ≤ b i) :
    Generates S g (fun i => Wired.reserve (c i) (b i) (hb i)) := by
  refine ⟨t,?_,?_⟩
  · intro i n m p q f h
    exact v.natural i (h.take (hb i))
  · intro T r h n p hp
    exact v.emit h (hp.take (fun i => hb (r i)))

theorem around (v : Generates S g c) (w : Generates S h x) :
    Generates S (fun i => 8*g i+h i) (fun i => Wired.around (c i) (x i)) := by
  exact ((v.seq w).seq v.adj).mono fun i => by omega

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
