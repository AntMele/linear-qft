import UnitaryQFT.Printer.WordOps
import UnitaryQFT.Drawing.Choose

/-! The program for a projected block prints the compute, action and inverse lists. The defining complex function is used only in the proof. -/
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

open BitPlans Drawing
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {f v : ∀ i, A i → ℂ} {φ : ∀ i, B i → ℂ}
  {l : ∀ i, A i → B i} {l₁ : ∀ i, A i → Bool}
  {z : ∀ i, Block (f i) (g i)} {w : ∀ i, Block (v i) (h i)}
  {y₁ : ∀ i, Block (φ i) (g i)} {t : ∀ i, Code (l i) (n i)}
  {t₁ : ∀ i, Code (l₁ i) (n i)} {e₁ : ∀ i, Pos (B i) ≃ Fin (b i)}

def Blocks (S : Frame) {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {f : ∀ i, A i → ℂ} {g : S → ℕ} (z : ∀ i, Block (f i) (g i)) : Prop :=
  Generates S g (fun i => (z i).circuit)

theorem Generates.readFlag (S : Frame) :
    Generates S (fun _ => 515) (fun _ => Series.readFlag) := by
  have p : Generates S (fun _ => 2) (fun _ => Series.phaseI) :=
    Generates.literal (orderBool S) (.const S 1) (.const S 0)
      (Lists.constant S ([.T 0,.T 0] : List (Gate 1)))
  have d : Generates S (fun _ => 6) (fun _ => Payloads.discardSet) :=
    (Generates.copy (orderBool S) (.const S 1) (Map.inr S _ _)).hide (orderBool S) (.const S 1)
  have f : Generates S (fun _ => 506) (fun _ => Payloads.negativeSet) :=
    (Generates.nzSign (.const S 1)).view (orderBool S).back
  exact ((p.right _).seq (((f.right _).seq (d.left _)).left _)).mono (fun _ => by decide)

theorem orderFlags (S : Frame) : Order S (fun _ => Series.flagOrder) :=
  (orderTwo S).join (orderBool S) (.const S 2)

namespace Blocks
theorem circuit (u : Blocks S z) : Generates S g (fun i => (z i).circuit) := u

theorem transport (u : Blocks S z) (q : Along T S r) : Blocks T (fun i => z (r i)) :=
  u.circuit.pull q

theorem bound (u : Blocks S z) (p : ∀ i, g i ≤ h i) :
    Blocks S (fun i => (z i).bound (p i)) := u.circuit.mono p

theorem same (u : Blocks S z) (p : ∀ i x, f i x = v i x) :
    Blocks S (fun i => (z i).same (p i)) := u

theorem prod (u : Blocks S z) (q : Blocks S w) :
    Blocks S (fun i => (z i).prod (w i)) := u.circuit.seq q.circuit

theorem pull (u : Blocks S y₁) (q : Codes S t) (o : Order S e₁) (fb : FastNat S b) :
    Blocks S (fun i => (y₁ i).pull (e₁ i) (t i)) := q.plan.use u.circuit o fb

theorem star (u : Blocks S z) : Blocks S (fun i => (z i).star) := u.circuit.adj

theorem average {f : ∀ i, A i × B i → ℂ} {p : ∀ i, Block (f i) (g i)}
    (u : Blocks S p) (o : Order S e₁) (fb : FastNat S b) :
    Blocks S (fun i => (p i).average (e₁ i)) := (u.circuit.packRight o).mean fb

theorem amp (u : Blocks S z) (o : Order S e) (fm : FastNat S m) :
    Blocks S (fun i => (z i).amp (e i)) :=
  (u.circuit.amplify o fm).mono (by intro i; have := (z i).cost.space; omega)

theorem scaled (u : Blocks S z) : Blocks S (fun i => (z i).scaled) :=
  u.circuit.seq (Generates.half S A)

theorem flags {f : ∀ i, A i → Series.Flag} {p : ∀ i, Code (f i) (g i)}
    (q : Codes S p) : Blocks S (fun i => Block.flags (f i) (p i)) :=
  q.plan.use (Generates.readFlag S) (orderFlags S) (.const S 3)

theorem test (q : Codes S t₁) : Blocks S (fun i => Block.test (t₁ i)) := by
  have c := Codes.fixed (Fast.constant S false) A
  exact (flags ((q.inv.both c).both c)).circuit.mono (by intro i; omega)

theorem sign (q : Codes S t₁) : Blocks S (fun i => Block.sign (t₁ i)) := by
  have c := Codes.fixed (Fast.constant S false) A
  exact (flags ((c.both q).both c)).circuit.mono (by intro i; omega)

theorem guard (u : Blocks S z) (q : Codes S t₁) (o : Order S e) (fm : FastNat S m) :
    Blocks S (fun i => (z i).guard (e i) (t₁ i)) :=
  (sign q).circuit.whenSet u.circuit o fm

theorem choose (o : Order S e) (fm : FastNat S m) (q : Codes S t₁)
    (u : Blocks S z) (p : Blocks S w) :
    Blocks S (fun i => Block.choose (e i) (t₁ i) (z i) (w i)) :=
  ((u.guard q o fm).prod (p.guard q.inv o fm)).circuit.mono (by intro i; omega)

theorem onFirst (u : Blocks S z) (B : S → Type) [∀ i, Reg (B i)]
    [∀ i, Key (Pos (B i))] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] :
    Blocks S (fun i => (z i).onFirst (B i)) := u.circuit.left B

theorem onSecond (u : Blocks S z) (B : S → Type) [∀ i, Reg (B i)]
    [∀ i, Key (Pos (B i))] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] :
    Blocks S (fun i => (z i).onSecond (B i)) := u.circuit.right B

theorem midpoint (o : Order S e) (fm : FastNat S m) (u : Blocks S z) (p : Blocks S w) :
    Blocks S (fun i => Block.midpoint (e i) (z i) (w i)) := by
  have q : Codes S (fun i => Block.parity (A i)) :=
    Plans.fromRead (orderBool S) (.const S 1) ⟨fun _ _ h => (h.inr _).inr _⟩
  have c := choose (o.join (orderBool S) fm) fm.succ q
    (u.onFirst (fun _ => Bool)) (p.onFirst (fun _ => Bool))
  exact (c.average (orderBool S) (.const S 1)).circuit.mono (by intro i; omega)
end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
