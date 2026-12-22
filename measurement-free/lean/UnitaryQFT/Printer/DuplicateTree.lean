import UnitaryQFT.Printer.DuplicateLayer

/-! Print from the leaves upwards. Only the root can have an arbitrary input length. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}


private theorem subcost_mono (c : Compact.Machine) (p a : ℕ) :
    Monotone (fun k => Replicate.cost c p a k (c.size (2^k))) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Replicate.cost.eq_2]
  exact Nat.le_add_left _ _

namespace Packed

theorem tree (y : Packed S l) (q : HasGraph S c.net.reader)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => produceCode (l i) c (p i) (k i) (c.size (2^k i))) := by
  have B := ((FastNat.const S (Replicate.scale c)).mul (fk.two tk)).mul
    (((fk.add fp).add y.width).succ)
  have U (i : S) := (c.size_le (show 0 < 2 ^ k i by positivity)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have C := B.bits.le (fun i => Replicate.cost_le c (k i) (p i) (a i) (U i))
  apply Codes.iterate (z:=fun i j => produceCode (l i) c (p i) j (c.size (2^j)))
    (u:=fun i j => Replicate.pinOrder (l i) (c.size (2^j)) (p i))
    (v:=fun i j => Replicate.pinOrder (l i) (c.size (2^j)) (p i))
    fk tk C (fun i _ h => subcost_mono c (p i) (a i) h) (Budget.id S _)
  · intro T r l j fj hj
    have X := (fj.two ((tk.pull l.toOver).le hj)).size c
    have W := (y.pull l).pitch X (fp.pull l)
    have E := (y.pull l).pinOrder X (fp.pull l)
    exact ⟨W,E,W,E⟩
  · exact y.leaf (c:=c) q (.const S (c.size (2^0))) fp hp
  intro T r l j fj hj prev
  have tj := (tk.pull l.toOver).le (fun i => (hj i).le)
  exact (y.pull l).layer (c:=c) (q.pull l) ((fj.succ.two tj.inc).size c)
    (fp.pull l) (fun i => hp (r i)) fj tj prev

private theorem replaceDepth {c : Compact.Machine} (h : ∀ i, k i = n i)
    (u : Codes S (fun i => produceCode (l i) c (p i) (n i) (m i))) :
    Codes S (fun i => produceCode (l i) c (p i) (k i) (m i)) := by
  rw [funext h]
  exact u

theorem produce (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => produceCode (l i) c (p i) (k i) (m i)) := by
  apply Codes.branch (P:=fun i => k i = 0) (fk.eq (.const S 0))
  · intro T r h hr
    apply replaceDepth (n:=fun _ => 0) hr
    exact (y.pull h).leaf (c:=c) (q.pull h) (fm.pull h) (fp.pull h) (fun i => hp (r i))
  intro T r h hr
  have L := (fk.pull h).sub (.const T 1)
  have W := (tk.pull h.toOver).le (fun i => Nat.sub_le (k (r i)) 1)
  have H (i : T) : k (r i) = k (r i)-1+1 := by specialize hr i; omega
  have R := (y.pull h).tree (c:=c) (q.pull h) (fp.pull h) (fun i => hp (r i)) L W
  have V := (y.pull h).layer (c:=c) (q.pull h) (fm.pull h) (fp.pull h)
    (fun i => hp (r i)) L W R
  exact replaceDepth (n:=fun i => k (r i)-1+1) H V

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
