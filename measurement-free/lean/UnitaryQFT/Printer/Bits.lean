import UnitaryQFT.Printer.Control

/-! The reversible bit operations print fixed sequences on the supplied data addresses. An arbitrary register permutation has to provide a verified program for these addresses. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


open Listing.Control
variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
variable {j l z : ∀ i, Pos (A i)}

namespace Generates

theorem flipAt (u : Fast S j) :
    Generates S (fun _ => 6) (fun i => Wired.flipAt (A:=A i) (j i)) := by
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n m p q w t
    simp only [Wired.flipAt,Amplifier.notGate,powT,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,Gate.relocate,t.data]
  · intro T r t n p hp
    exact Lists.notGate (hp.data.app (u.pull t))

theorem toggle (u : Fast S j) (v : Fast S l) (d : ∀ i, j i ≠ l i) :
    Generates S (fun _ => 1) (fun i => Wired.toggle (A:=A i) (j i) (l i) (d i)) := by
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n m p q w t
    simp only [Wired.toggle,List.map_cons,List.map_nil,Gate.relocate,t.data]
  · intro T r t n p hp
    exact Lists.cnot (hp.data.app (u.pull t)) (hp.data.app (v.pull t)) _

theorem double (u : Fast S j) (v : Fast S l) (w : Fast S z)
    (d : ∀ i, j i ≠ l i) (d₁ : ∀ i, j i ≠ z i) (d₂ : ∀ i, l i ≠ z i) :
    Generates S (fun _ => 37)
      (fun i => Wired.double (A:=A i) (j i) (l i) (z i) (d i) (d₁ i) (d₂ i)) := by
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n m p q r t
    simp only [Wired.double,toff,ccz,xorT,tripleT,powT,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,Gate.relocate,t.data]
  · intro T r t n p hp
    exact Lists.toff (hp.data.app (u.pull t)) (hp.data.app (v.pull t))
      (hp.data.app (w.pull t)) _ _ _

theorem either {I J : S → Type} [∀ i, Key (I i)] [∀ i, Key (J i)]
    {u : ∀ i, I i ⊕ J i} (a : Fast S u)
    (l : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, I (r i)}, Fast T x →
      (∀ i, u (r i) = .inl (x i)) → Generates T (fun i => g (r i)) (fun i => c (r i)))
    (v : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {x : ∀ i, J (r i)}, Fast T x →
      (∀ i, u (r i) = .inr (x i)) → Generates T (fun i => g (r i)) (fun i => c (r i))) :
    Generates S g c := by
  apply Generates.branch a.side
  · intro T r h e
    choose y hy using fun i => Sum.isRight_iff.mp (e i)
    exact v h ((a.pull h).pickR hy) hy
  · intro T r h e
    have hc (i : T) : (u (r i)).isLeft = true := by simpa using e i
    choose x hx using fun i => Sum.isLeft_iff.mp (hc i)
    exact l h ((a.pull h).pickL hx) hx

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
