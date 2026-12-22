import UnitaryQFT.Printer.Adder
import UnitaryQFT.Printer.Mean
import UnitaryQFT.Logic.Use

/-! For a reversible computation we generate its work width as well as the circuit that writes its output. -/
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

variable {R : S → Type} [∀ i, Reg (R i)] [∀ i, Key (Pos (R i))]
  {v : ∀ i, Pos (B i) ≃ Fin (b i)} {t : ∀ i, Read (A i) (B i)}
  {f : ∀ i, Plan (A i) (B i)} {j : ∀ i, Plan (A i) (D i)}
  {l : ∀ i, Plan (B i) (D i)}

structure Plans (S : Frame) {A B : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)]
    [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))]
    (g : S → ℕ) (f : ∀ i, Plan (A i) (B i)) : Prop where
  extra : FastNat S (fun i => (f i).extra)
  code : Generates S g (fun i => (f i).code)

theorem Generates.packRight {z : ∀ i, Circuit (A i × B i)} (u : Generates S g z)
    (w : Order S v) : Generates S g (fun i => Wired.packRight (v i) (z i)) :=
  u.view ((Order.refl S _).sum w).go

namespace Plans

theorem pull (u : Plans S g f) (z : Along T S r) :
    Plans T (fun i => g (r i)) (fun i => f (r i)) :=
  ⟨u.extra.pull z,u.code.pull z⟩

theorem mono (u : Plans S g f) (v : ∀ i, g i ≤ h i) : Plans S h f :=
  ⟨u.extra,u.code.mono v⟩

theorem pack {z : ∀ i, Circuit ((A i × B i) × R i)} {y : ∀ i, Pos (R i) ≃ Fin (d i)}
    (u : Generates S g z) (w : Order S y) (fd : FastNat S d) :
    Plans S g (fun i => Plan.pack (y i) (z i)) :=
  ⟨fd,u.packRight w⟩

theorem clean {z : ∀ i, Circuit (A i × B i)} (u : Generates S g z) :
    Plans S g (fun i => Plan.clean (z i)) :=
  ⟨FastNat.const S 0,u.left _⟩

theorem fromRead (o : Order S v) (fb : FastNat S b) (w : Map S t) :
    Plans S (fun i => 6*b i) (fun i => Plan.fromRead (v i) (t i)) :=
  clean (Generates.copy o fb w)

theorem use (u : Plans S g f) (z : Generates S h y) (o : Order S v) (fb : FastNat S b) :
    Generates S (fun i => 9*g i+h i+b i) (fun i => (f i).use (v i) (y i)) :=
  (((u.code.around ((z.right A).left _)).hide (orderWord _) u.extra).hide o fb).mono
    (by intro i; omega)

end Plans

macro "sum_addresses" : tactic =>
  `(tactic| (repeat' apply Map.elim
             all_goals
               constructor
               intro T r l x hx
               repeat' first | exact hx | apply Fast.inl | apply Fast.inr))

namespace Plans

theorem pair (u : Plans S g f) (w : Plans S h j) :
    Plans S (fun i => g i+h i) (fun i => (f i).pair (j i)) := by
  unfold Plan.pair
  refine pack (Generates.seq (Generates.view (u.code.left _) ?_)
    (Generates.view (w.code.left _) ?_)) (orderFinSum u.extra _) (u.extra.add w.extra)
  · simp only [Plan.pairFirstW,Equiv.coe_fn_mk]
    sum_addresses
  · simp only [Plan.pairNextW,Equiv.coe_fn_mk]
    sum_addresses

theorem chain (u : Plans S g f) (w : Plans S h l) (o : Order S v) (fb : FastNat S b) :
    Plans S (fun i => b i+g i+h i) (fun i => (f i).chain (v i) (l i)) := by
  unfold Plan.chain
  refine (pack (Generates.seq (Generates.view (u.code.left _) ?_)
    (Generates.view (w.code.left _) ?_)) ((o.join (orderWord _) fb).join (orderWord _)
      (fb.add u.extra)) ((fb.add u.extra).add w.extra)).mono (by intro i; omega)
  · simp only [Plan.chainFirstW,Equiv.coe_fn_mk]
    sum_addresses
  · simp only [Plan.chainNextW,Equiv.coe_fn_mk]
    sum_addresses

theorem act {z : ∀ i, Circuit (B i × D i)} (u : Plans S g f) (w : Generates S h z)
    (o : Order S v) (fb : FastNat S b) :
    Generates S (fun i => 9*g i+h i+b i) (fun i => (f i).act (v i) (z i)) := by
  unfold Plan.act
  refine ((Generates.around (Generates.view (u.code.left _) ?_)
    (Generates.view (w.left _) ?_)).hide (o.join (orderWord _) fb)
    (fb.add u.extra)).mono (by intro i; omega)
  · simp only [Plan.sourceW,Equiv.coe_fn_mk]
    sum_addresses
  · simp only [Plan.targetW,Equiv.coe_fn_mk]
    sum_addresses

end Plans

end UnitaryQFT.Preprocessing.Wired.Printer
