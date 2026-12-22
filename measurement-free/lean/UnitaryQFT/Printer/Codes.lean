import UnitaryQFT.Printer.Address
import UnitaryQFT.BitPlans.Gather

/-! Printing certified Boolean computations. The function specification and its proof supply no input to the printer. -/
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
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (D i)]
variable {f : ∀ i, A i → B i} {l : ∀ i, A i → D i} {v : ∀ i, B i → D i}
  {z : ∀ i, Code (f i) (g i)} {w : ∀ i, Code (l i) (h i)} {t : ∀ i, Code (v i) (h i)}
  {e₁ : ∀ i, Pos (B i) ≃ Fin (b i)} {e₂ : ∀ i, Pos (D i) ≃ Fin (d i)}
  {e₀ : ∀ i, Pos (A i) ≃ Fin (a i)}

def Codes (S : Frame) {A B : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)]
    [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (B i)] {f : ∀ i, A i → B i} {g : S → ℕ}
    (c : ∀ i, Code (f i) (g i)) : Prop := Plans S g (fun i => (c i).plan)

namespace Codes
theorem plan (u : Codes S z) : Plans S g (fun i => (z i).plan) := u

theorem pull (u : Codes S z) (t : Along T S r) : Codes T (fun i => z (r i)) :=
  u.plan.pull t

theorem weaken (u : Codes S z) (p : ∀ i, g i ≤ h i) :
    Codes S (fun i => (z i).weaken (p i)) := u.plan.mono p

theorem same {v : ∀ i, A i → B i} (u : Codes S z) (p : ∀ i x, f i x = v i x) :
    Codes S (fun i => (z i).same (p i)) := u

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (D i)]

theorem read {t : ∀ i, Read (A i) (B i)} (u : Map S t) (o : Order S e₁)
    (fb : FastNat S b) (p : ∀ i, Reads (t i) (f i)) :
    Codes S (fun i => Code.read (p i) (e₁ i)) := Plans.fromRead o fb u

theorem both (u : Codes S z) (p : Codes S w) :
    Codes S (fun i => (z i).both (w i)) := u.plan.pair p.plan

theorem thenDo (u : Codes S z) (p : Codes S t) (o : Order S e₁) (fb : FastNat S b) :
    Codes S (fun i => (z i).thenDo (e₁ i) (t i)) := u.plan.chain p.plan o fb

theorem pre {q : ∀ i, D i → A i} {x : ∀ i, Read (D i) (A i)} (u : Codes S z)
    (v : Map S x) (o : Order S e₀) (fa : FastNat S a) (p : ∀ i, Reads (x i) (q i)) :
    Codes S (fun i => (z i).pre (p i) (e₀ i)) :=
  (((read v o fa p).thenDo u o fa).plan.mono (by intro i; omega))

theorem map {x : ∀ i, Read (B i) (D i)} (u : Codes S z)
    (q : Map S x) (o : Order S e₁) (fb : FastNat S b) (o' : Order S e₂)
    (fd : FastNat S d) (p : ∀ i, Reads (x i) (v i)) :
    Codes S (fun i => (z i).map (p i) (e₁ i) (e₂ i)) :=
  u.thenDo (read q o' fd p) o fb

theorem fixed {x : S → Bool} (q : Fast S x) (A : S → Type) [∀ i, Reg (A i)]
    [∀ i, Key (Pos (A i))] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Codes S (fun i => Code.fixed (x i) (A i)) :=
  Plans.fromRead (orderBool S) (FastNat.const S 1) (Map.const _ (q.inl _))

theorem wire {x : ∀ i, Pos (A i)} (q : Fast S x) :
    Codes S (fun i => Code.wire (A:=A i) (x i)) :=
  Plans.fromRead (orderBool S) (FastNat.const S 1) (Map.const _ (q.inr _))

omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem write (u : Codes S z) (o : Order S e₁) (fb : FastNat S b) :
    Generates S (fun i => 9*g i+7*b i) (fun i => (z i).write (e₁ i)) :=
  (u.plan.act (Generates.copy o fb (Map.inr S _ _)) o fb).mono (by intro i; omega)

variable {I J L : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (L i)]
theorem gather {w : ∀ i, Index (I i)} {y : ∀ i, I i → A i → B i}
    {x : ∀ i j, Code (y i j) (g i)} (ui : Indexing S w) (o : Order S e₁)
    (fb : FastNat S b) (fg : FastNat S g)
    (p : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, I (r i)}, Fast T j →
      Codes T (fun i => x (r i) (j i))) :
    Codes S (fun i => Code.gather (w i) (e₁ i) (x i)) := by
  have cap := ((FastNat.const S 9).mul fg).add ((FastNat.const S 7).mul fb)
  unfold Codes Code.gather
  apply Plans.clean
  apply Generates.pool ui.count cap cap
  intro T r l j hj
  have h := ui.order.go.on l hj
  exact ((p l h).write (o.pull l) (fb.pull l)).slot h

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
