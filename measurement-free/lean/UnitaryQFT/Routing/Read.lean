import UnitaryQFT.Events.Execute

/-! Compose fixed wire selections before emitting gates. A projection of a record requires only the selected bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

variable [Reg A] [Reg B] [Reg D] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]


structure Wires (A B : Type) [Reg A] [Reg B] where
  get : A → B
  pins : Pos B → Pos A
  good : ∀ x j, atBit (get x) j = atBit x (pins j)

namespace Wires

@[inline] def root (A : Type) [Reg A] : Wires A A := ⟨id,id,fun _ _ => rfl⟩

@[inline] def fst (c : Wires A (B × D)) : Wires A B :=
  ⟨fun x => (c.get x).1,fun j => c.pins (Sum.inl j),fun x j => c.good x (Sum.inl j)⟩

@[inline] def snd (c : Wires A (B × D)) : Wires A D :=
  ⟨fun x => (c.get x).2,fun j => c.pins (Sum.inr j),fun x j => c.good x (Sum.inr j)⟩

@[inline] def idx (c : Wires A (I → B)) (i : I) : Wires A B :=
  ⟨fun x => c.get x i,fun j => c.pins (i,j),fun x j => c.good x (i,j)⟩

@[inline] def pair (c : Wires A B) (d : Wires A D) : Wires A (B × D) :=
  ⟨fun x => (c.get x,d.get x),Sum.elim c.pins d.pins,
    by rintro x (j|j);exact c.good x j;exact d.good x j⟩

@[inline] def array (c : I → Wires A B) : Wires A (I → B) :=
  ⟨fun x i => (c i).get x,fun j => (c j.1).pins j.2,fun x j => (c j.1).good x j.2⟩

@[inline] def read (c : Wires A B) (e : Pos B ≃ Fin b) : Code c.get (6*b) :=
  Code.read (r:=fun j => Sum.inr (c.pins j)) c.good e

@[inline] def word (c : Wires A (Word w)) : Code c.get (6*w) := c.read (wordOrder w)

@[inline] def flag (c : Wires A Bool) : Code c.get 6 := c.read boolOrder

@[inline] def project (c : Wires A B) (e : Pos B ≃ Fin b) {f : B → D} (v : Code f g) :
    Code (fun x => f (c.get x)) (7*b+g) := ((c.read e).thenDo e v).weaken (by omega)

@[inline] def act (c : Wires A B) (e : Pos B ≃ Fin b) {f : B → ℂ} (v : Block f g) :
    Block (fun x => f (c.get x)) (55*b+g) :=
  (v.pull e (c.read e)).bound (by omega)

end Wires

@[inline] def product {f : Fin m → A → ℂ} (c : ∀ i, Block (f i) g) :
    Block (fun x => ∏ i, f i x) (m*g) :=
  ⟨pool g m (fun i => (c i).circuit) (fun i => (c i).cost.space),
    pool_diagonal _ (fun i => (c i).works), pool_size _ (fun i => (c i).cost) le_rfl⟩

@[inline] def filter {f : A → ℂ} {b : A → Bool} (x : Block f g) (c : Code b n) :
    Block (fun z => if b z then f z else 0) (9*n+810+g) :=
  ((Block.test c).prod x).same fun z => by cases b z <;> simp

end Routing

end UnitaryQFT.Preprocessing.Wired
