import UnitaryQFT.Printer.State
import UnitaryQFT.Printer.Codes

/-! A cached gate list can be placed on any computed layout. Its two stored dimensions suffice to plan the enclosing circuit. -/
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

theorem width_gate {n : ℕ} (x : Gate n) : width x ≤ n.size + 1 := by
  have b₀ : Nat.size 0 ≤ n.size+1 := (Nat.size_le.mpr (by decide : 0 < 2^1)).trans (by omega)
  have b₁ : Nat.size 1 ≤ n.size+1 := (Nat.size_le.mpr (by decide : 1 < 2^1)).trans (by omega)
  have v (j : Fin n) : j.val.size ≤ n.size := Nat.size_le_size j.isLt.le
  cases x with
  | H j =>
    change max (Nat.size 0) j.val.size ≤ n.size + 1
    exact max_le b₀ ((v j).trans (Nat.le_succ _))
  | T j =>
    change max (Nat.size 1) (max (Nat.size 0) j.val.size) ≤ n.size + 1
    exact max_le b₁ (max_le b₀ ((v j).trans (Nat.le_succ _)))
  | CNOT j k h =>
    change max (Nat.size 1) (max (Nat.size 1) (max j.val.size k.val.size)) ≤ n.size + 1
    exact max_le b₁ (max_le b₁ ((max_le (v j) (v k)).trans (Nat.le_succ _)))

theorem Lists.gates {l : ∀ i, List (Gate (n i))} (hn : Narrow S n)
    (u : Builds S g (fun i => encode (l i))) (v : ∀ i, (l i).length ≤ g i) :
    Lists S g l := by
  obtain ⟨d,h⟩ := tiny_iff.mp (Budget.inc hn)
  exact ⟨u,v,d,fun i j _ => (width_gate j).trans (h i)⟩

theorem Generates.storage (fc : Generates S g c) (fe : Order S e) (fm : FastNat S m)
    (fa : FastNat S a) :
    Stored S g a (fun i => (c i).aux) (fun i => encode (Wired.compile (c i) (e i))) :=
  ⟨fa,fc.aux,(fc.compile fe fm).program⟩

theorem Generates.restore (fe : Order S e) (fm : FastNat S m)
    (nc : ∀ i, Natural (c i)) (hc : ∀ i, Size (c i) (g i))
    (u : FastNat S (fun i => (c i).aux))
    (l : Builds S g (fun i => encode (Wired.compile (c i) (e i)))) :
    Generates S g c :=
  Generates.fromList fe fm u nc
    (Lists.gates (fm.add u).bits l (fun i => (hc i).compile _))

def Frame.one (S : Frame) (i : S) : Frame :=
  ⟨Unit,fun _ => S.p i,fun _ => S.input i,fun _ => S.bank i⟩

theorem Along.one (S : Frame) (i : S) : Along (S.one i) S (fun _ => i) :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,Quick.input _⟩

theorem generated_natural {X : S → ℕ → Type} [∀ i j, Reg (X i j)]
    [∀ i j, Key (Pos (X i j))] {c : ∀ i j, Circuit (X i j)} {p f : S → ℕ → ℕ}
    (b : FastNat S (fun i => f i 0) ∧ Generates S (fun i => p i 0) (fun i => c i 0))
    (w : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) →
      FastNat T (fun i => f (r i) (j i)) →
      Generates T (fun i => p (r i) (j i)) (fun i => c (r i) (j i)) →
      FastNat T (fun i => f (r i) (j i+1)) ∧
        Generates T (fun i => p (r i) (j i+1)) (fun i => c (r i) (j i+1))) :
    ∀ i j, j ≤ n i → Natural (c i j) := by
  intro i j hj
  have t := Along.one S i
  suffices FastNat (S.one i) (fun _ => f i j) ∧
      Generates (S.one i) (fun _ => p i j) (fun _ => c i j) from @this.2.natural ()
  induction j with
  | zero => exact ⟨b.1.pull t,b.2.pull t⟩
  | succ j ih =>
    have u := ih (by omega)
    exact w t (.const _ j) (fun _ => hj) u.1 u.2

end UnitaryQFT.Preprocessing.Wired.Printer
