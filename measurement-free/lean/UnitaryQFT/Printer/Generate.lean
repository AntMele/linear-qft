import UnitaryQFT.Printer.Natural

/-! To generate a circuit it suffices to compute its width and one list in a fixed order. The last scan sends each wire to its requested location. For sequential composition the two lists may also be generated directly in their final locations. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


structure Generates (S : Frame) {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    (g : S → ℕ) (c : ∀ i, Circuit (A i)) : Prop where
  aux : FastNat S (fun i => (c i).aux)
  natural : ∀ i, Natural (c i)
  emit : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {n : T → ℕ}
    {p : ∀ i, Place (A (r i)) (n i) (c (r i)).aux}, Placed T p →
      Lists T (fun i => g (r i)) (fun i => (c (r i)).emit (p i))

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}

namespace Generates

theorem pull (a : Generates S g c) (t : Along T S r) :
    Generates T (fun i => g (r i)) (fun i => c (r i)) :=
  ⟨a.aux.pull t,fun i => a.natural (r i),fun h => a.emit (t.comp h)⟩

theorem mono (u : Generates S g c) (v : ∀ i, g i ≤ h i) : Generates S h c :=
  ⟨u.aux,u.natural,fun t _ _ p => (u.emit t p).mono fun _ => v _⟩

theorem tight (u : Generates S g c) (t : Budget S h g)
    (v : ∀ i, Size (c i) (h i)) : Generates S h c := by
  refine ⟨u.aux,u.natural,?_⟩
  intro T r l n p hp
  exact (u.emit l hp).tighten (t.pull l.toOver) (fun i => (v _).length (p i))

theorem compile (a : Generates S g c) (w : Order S e) (fm : FastNat S m) :
    Lists S g (fun i => Wired.compile (c i) (e i)) :=
  a.emit (Along.id S) (Placed.initial w fm _)

theorem fromList (w : Order S e) (fm : FastNat S m)
    (fa : FastNat S (fun i => (c i).aux)) (hn : ∀ i, Natural (c i))
    (l : Lists S g (fun i => Wired.compile (c i) (e i))) :
    Generates S g c := by
  refine ⟨fa,hn,?_⟩
  intro T r t n p hp
  have z := (l.pull t).relocate (e:=fun i => embed (e (r i)) (p i)) (hp.embed (w.pull t) (fm.pull t))
  simpa only [fun i => Natural.place (hn (r i)) (e (r i)) (p i)] using z

theorem literal {l : ∀ i, List (Gate (m i+a i))} (w : Order S e)
    (fm : FastNat S m) (fa : FastNat S a) (b : Lists S g l) :
    Generates S g (fun i => Wired.literal (e i) (l i)) := by
  refine ⟨fa,fun i => natural_literal (e i) (l i),?_⟩
  intro T r t n p hp
  exact (b.pull t).relocate (e:=fun i => embed (e (r i)) (p i)) (hp.embed (w.pull t) (fm.pull t))

theorem seq (v : Generates S g c) (w : Generates S h x) :
    Generates S (fun i => g i+h i) (fun i => Wired.seq (c i) (x i)) := by
  refine ⟨v.aux.add w.aux,?_,?_⟩
  · intro i n m p q e t
    simp only [Wired.seq,List.map_append,v.natural i t.fst,w.natural i t.snd]
  · intro T r t n p hp
    exact (v.emit t hp.fst).append (w.emit t (hp.snd (v.aux.pull t)))

theorem adj (v : Generates S g c) :
    Generates S (fun i => 7*g i) (fun i => Wired.adj (c i)) := by
  refine ⟨v.aux,?_,?_⟩
  · intro i n m p q e t
    simp only [Wired.adj,move_backwards,v.natural i t]
  · intro T r t n p hp
    exact (v.emit t hp).backwards

theorem empty (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))] :
    Generates S (fun _ => 0) (fun i => Wired.empty (A i)) :=
  ⟨FastNat.const S 0,fun _ => by intro _ _ _ _ _ _;rfl,fun _ _ _ _ => Lists.empty _ _⟩

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
