import UnitaryQFT.Printer.Codes
import UnitaryQFT.BitPlans.Gates

/-! A conjunction uses one Toffoli instruction sequence per output. Unchanged input wires may be read repeatedly. -/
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

open BitPlans
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {f l y₁ : ∀ i, A i → Bool}
    {z : ∀ i, Code (f i) (g i)} {w : ∀ i, Code (l i) (h i)} {t : ∀ i, Code (y₁ i) (d i)}

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Generates.productBit {a : ∀ i, Pos (A i)} {b : ∀ i, Pos (B i)} {d : ∀ i, Pos (D i)}
    (x : Fast S a) (y : Fast S b) (z : Fast S d) :
    Generates S (fun _ => 37)
      (fun i => Arguments.productBit (A:=A i) (B:=B i) (D:=D i) (a i) (b i) (d i)) :=
  Generates.double ((x.inl _).inl _) ((y.inr _).inl _) (z.inr _) _ _ _

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Plans.conjunction {u : ∀ i, Pos (D i) → Pos (A i)} {v : ∀ i, Pos (D i) → Pos (B i)}
    {o : ∀ i, Pos (D i) ≃ Fin (d i)} (ord : Order S o)
    (fd : FastNat S d) (x : Map S u) (y : Map S v) :
    Plans S (fun i => 37*d i)
      (fun i => Arguments.conjunction (A:=A i) (B:=B i) (D:=D i) (o i) (u i) (v i)) := by
  apply Plans.clean
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n k p q e he
    dsimp only [Arguments.writeProducts]
    apply map_chunks
    intro j
    simp only [Arguments.productBit,Wired.double,Control.toff,Control.ccz,Control.xorT,
      Control.tripleT,Control.powT,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,Gate.relocate,he.data]
  · intro T r l n p hp
    dsimp only [Arguments.writeProducts,Wired.order]
    apply Lists.mono (g:=fun i => d (r i)*37) _ (fun i => (Nat.mul_comm ..).le)
    apply ((Lists.range (fd.pull l)).map (ord.back.pull l)).flatMap (FastNat.const T 37)
    intro U s q j hj
    exact (Generates.productBit (A:=fun i => A (r (s i))) (B:=fun i => B (r (s i)))
      (D:=fun i => D (r (s i))) (x.on (l.comp q) hj) (y.on (l.comp q) hj) hj).emit
      (Along.id U) (hp.pull q)

theorem orderTwo (S : Frame) : Order S (fun _ => Code.bitsTwo) :=
  (orderBool S).join (orderBool S) (.const S 1)

namespace Codes
theorem andGate (S : Frame) : Codes S (fun _ => Code.andGate) :=
  Plans.conjunction (orderBool S) (FastNat.const S 1)
    (Map.const _ (Fast.trivial S)) (Map.const _ (Fast.trivial S))

theorem xorGate (S : Frame) : Codes S (fun _ => Code.xorGate) := by
  unfold Codes Code.xorGate
  apply Plans.clean
  apply Generates.seq (g:=fun _ => 6) (h:=fun _ => 6)
  · apply Generates.copy (orderBool S) (.const S 1)
    exact ⟨fun _ _ h => (h.inl _).inr _⟩
  · apply Generates.copy (orderBool S) (.const S 1)
    exact ⟨fun _ _ h => (h.inr _).inr _⟩

theorem meet (u : Codes S z) (v : Codes S w) :
    Codes S (fun i => (z i).meet (w i)) :=
  ((u.both v).thenDo (andGate S) (orderTwo S) (.const S 2)).plan.mono (by intro i; omega)

theorem xor (u : Codes S z) (v : Codes S w) :
    Codes S (fun i => (z i).xor (w i)) :=
  ((u.both v).thenDo (xorGate S) (orderTwo S) (.const S 2)).plan.mono (by intro i; omega)

theorem inv (u : Codes S z) :
    Codes S (fun i => (z i).inv) := (u.xor (fixed (Fast.constant S true) A)).plan.mono
      (by intro i; omega)

theorem disj (u : Codes S z) (v : Codes S w) :
    Codes S (fun i => (z i).disj (w i)) :=
  (u.inv.meet v.inv).inv.plan.mono (by intro i; omega)

theorem choose (u : Codes S t) (v : Codes S z) (x : Codes S w) :
    Codes S (fun i => (t i).choose (z i) (w i)) :=
  ((u.meet v).disj (u.inv.meet x)).plan.mono (by intro i; omega)
end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
