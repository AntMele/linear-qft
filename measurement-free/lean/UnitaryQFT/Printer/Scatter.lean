import UnitaryQFT.Printer.Codes
import UnitaryQFT.BitPlans.Negate

/-! In a sparse sum we enumerate the edges once. The endpoint maps and the source-bit map are evaluated only for the current edge. -/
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

variable {I J L : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (L i)]

theorem Generates.deposit {j : ∀ i, I i} {x : ∀ i, Read (A i) (Word (m i))}
    (u : FastNat S m) (t : Fast S j) (v : Map S x) :
    Generates S (fun i => 133*m i+1) (fun i => Wired.deposit (m i) (j i) (x i)) :=
  (((Plans.fromRead (orderWord _) u v).act (Generates.add u) (orderWord _) u).slot t).mono
    (by intro i; omega)

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem Plans.distribute {j : ∀ i, Index (J i)} {w : ∀ i, J i → I i}
    {x : ∀ i, J i → Read (A i) (Word (m i))} (u : FastNat S m) (t : Indexing S j)
    (v : Map S w) (a : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {k : ∀ i, J (r i)},
       Fast T k → Map T (fun i => x (r i) (k i))) :
    Plans S (fun i => (j i).count*(133*m i+1))
      (fun i => Wired.distribute (m i) (j i) (w i) (x i)) := by
  unfold Wired.distribute scatter
  apply Plans.clean
  apply Generates.pool t.count ((FastNat.const S 1).add u)
    (((FastNat.const S 133).mul u).succ)
  intro T q z l hl
  have hc := t.order.go.on z hl
  exact Generates.deposit (u.pull z) (v.on z hc) (a z hc)

theorem Plans.arrayPlus {j : ∀ i, Index (I i)} (u : FastNat S m) (t : Indexing S j) :
    Plans S (fun i => ((j i).count+(j i).count)*(133*m i+1))
      (fun i => Wired.arrayPlus (m i) (j i)) := by
  unfold Wired.arrayPlus
  apply Plans.distribute u (t.sum t) ((Map.refl S _).elim (Map.refl S _))
  intro T q z l hl
  constructor
  intro U r w p hp
  apply (hl.pull w).either
  · intro V s e k hk he
    simp only [he,Sum.elim_inl]
    exact ((hk.pair (hp.pull e)).inl _).inr _
  · intro V s e k hk he
    simp only [he,Sum.elim_inr]
    exact ((hk.pair (hp.pull e)).inr _).inr _

theorem orderSingle (m : S → ℕ) :
    Order S (fun i => BitPlans.Code.single (m i)) :=
  ⟨⟨fun _ _ h => h.snd⟩,⟨fun _ _ h => (Fast.trivial _).pair h⟩⟩

end UnitaryQFT.Preprocessing.Wired.Printer
