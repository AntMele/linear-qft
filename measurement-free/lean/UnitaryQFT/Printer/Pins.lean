import UnitaryQFT.Printer.Blocks
import UnitaryQFT.Routing.Read

/-! Wire selection is certified by an address calculation. Unused parts of the input register are never enumerated by a projection. -/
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

open BitPlans Drawing Routing
variable {u : ∀ i, Wires (A i) (B i)} {v : ∀ i, Wires (A i) (D i)}
    {o : ∀ i, Pos (B i) ≃ Fin (b i)}
variable {I J L : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (L i)]

def Pins (S : Frame) {A B : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)]
    [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))]
    (x : ∀ i, Wires (A i) (B i)) : Prop := Map S (fun i => (x i).pins)

namespace Pins
theorem map (a : Pins S u) : Map S (fun i => (u i).pins) := a
theorem pull (a : Pins S u) (t : Along T S r) : Pins T (fun i => u (r i)) := a.map.pull t

theorem root (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))] :
    Pins S (fun i => Wires.root (A i)) := Map.refl S _

theorem fst {x : ∀ i, Wires (A i) (B i × D i)} (h : Pins S x) :
    Pins S (fun i => (x i).fst) := (Map.inl S _ _).thenMap h.map

theorem snd {x : ∀ i, Wires (A i) (B i × D i)} (h : Pins S x) :
    Pins S (fun i => (x i).snd) := (Map.inr S _ _).thenMap h.map

theorem pair (a : Pins S u) (t : Pins S v) : Pins S (fun i => (u i).pair (v i)) :=
  a.map.elim t.map

theorem idx {x : ∀ i, Wires (A i) (I i → B i)} {j : ∀ i, I i} (h : Pins S x)
    (u : Fast S j) : Pins S (fun i => (x i).idx (j i)) :=
  ((Map.const _ u).pair (Map.refl S _)).thenMap h.map

theorem array {x : ∀ i, I i → Wires (A i) (B i)}
    (z : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {k : ∀ i, I (r i)},
       Fast T k → Pins T (fun i => x (r i) (k i))) :
    Pins S (fun i => Wires.array (x i)) :=
  ⟨fun h _ j => (z h j.fst).map.app j.snd⟩

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
theorem read (q : Pins S u) (e : Order S o) (fb : FastNat S b) :
    Codes S (fun i => (u i).read (o i)) :=
  Plans.fromRead e fb (q.map.thenMap (Map.inr S _ _))

theorem flag {x : ∀ i, Wires (A i) Bool} (q : Pins S x) :
    Codes S (fun i => (x i).flag) := q.read (orderBool S) (.const S 1)

theorem word {x : ∀ i, Wires (A i) (Word (b i))} (q : Pins S x) (fb : FastNat S b) :
    Codes S (fun i => (x i).word) := q.read (orderWord _) fb

theorem project {f : ∀ i, B i → D i} {x : ∀ i, Code (f i) (g i)}
    (q : Pins S u) (e : Order S o) (fb : FastNat S b) (t : Codes S x) :
    Codes S (fun i => (u i).project (o i) (x i)) :=
  ((q.read e fb).thenDo t e fb).plan.mono (by intro i; omega)

theorem act {f : ∀ i, B i → ℂ} {x : ∀ i, Block (f i) (g i)}
    (q : Pins S u) (e : Order S o) (fb : FastNat S b) (t : Blocks S x) :
    Blocks S (fun i => (u i).act (o i) (x i)) :=
  (t.pull (q.read e fb) e fb).circuit.mono (by intro i; omega)
end Pins

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
theorem Blocks.product {f : ∀ i, Fin (m i) → A i → ℂ}
    {x : ∀ i j, Block (f i j) (g i)} (fm : FastNat S m) (fg : FastNat S g)
    (z : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {k : ∀ i, Fin (m (r i))},
       Fast T k → Blocks T (fun i => x (r i) (k i))) :
    Blocks S (fun i => Routing.product (x i)) := by
  unfold Blocks Routing.product
  apply Generates.pool fm fg fg
  intro T q t j hj
  exact (z t hj).circuit

theorem Blocks.filter {f : ∀ i, A i → ℂ} {b : ∀ i, A i → Bool}
    {x : ∀ i, Block (f i) (g i)} {c : ∀ i, Code (b i) (n i)}
    (h : Blocks S x) (z : Codes S c) :
    Blocks S (fun i => Routing.filter (x i) (c i)) := (Blocks.test z).prod h

end UnitaryQFT.Preprocessing.Wired.Printer
