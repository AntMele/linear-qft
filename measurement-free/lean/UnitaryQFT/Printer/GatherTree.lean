import UnitaryQFT.Printer.GatherReturn

/-! Bound the work of gathering replies by the size of the tree and a polynomial in its depth. -/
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

open Gather
variable {R : ∀ i, Reducer (B i)}
    {C : ∀ i, Code (fun z : B i × B i => (R i).join z.1 z.2) (g i)}

private theorem reply_mono (c : Compact.Machine) (p a b g : ℕ) :
    Monotone (fun k => Gather.cost c p a b g k (c.size (2^k))) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Gather.cost.eq_2]
  exact Nat.le_add_left _ _

namespace Reduction

theorem tree (y : Reduction S R x C) (q : HasGraph S c.net.reader) (L : Packed S l)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (c.size (2^k i))) := by
  have B := ((FastNat.const S (Gather.overhead c)).mul (fk.two tk)).mul
    (((((fk.add fp).add L.width).add y.codec.width).add y.cost).succ)
  have U (i : S) := (c.size_le (show 0 < 2 ^ k i by positivity)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have bound := B.bits.le (fun i => Gather.cost_le c (k i) (p i) (a i) (b i) (g i) (U i))
  apply Codes.iterate (z:=fun i j => collectCode (R i) c (l i) (x i) (C i) (p i) j (c.size (2^j)))
    (u:=fun i j => busPins (l i) (x i) (c.size (2^j)) (c.size (2^j)) (p i))
    (v:=fun i j => arr (x i) (c.size (2^j)))
    fk tk bound (fun i _ h => reply_mono c (p i) (a i) (b i) (g i) h) (Budget.id S _)
  · intro T r l j fj hj
    have X := (fj.two ((tk.pull l.toOver).le hj)).size c
    have V := y.codec.pull l
    have H := L.pull l
    have W := X.mul V.width
    exact ⟨(H.pitch X (fp.pull l)).add W,H.bus V X _ (fp.pull l),W,V.arr _⟩
  · simp only [collectCode]; exact y.base (c:=c) q L (.const S (c.size (2^0))) fp hp
  intro T r l j fj hj prev
  have tj := (tk.pull l.toOver).le (fun i => (hj i).le)
  exact (y.pull l).layer (c:=c) (q.pull l) (L.pull l) ((fj.succ.two tj.inc).size c)
    (fp.pull l) (fun i => hp (r i)) fj tj prev

private theorem replaceDepth {c : Compact.Machine} (h : ∀ i, k i = n i)
    (u : Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (n i) (m i))) :
    Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (m i)) := by
  rw [funext h]
  exact u

theorem collect (y : Reduction S R x C) (q : HasGraph S c.net.reader) (L : Packed S l) (fm : FastNat S m)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (m i)) := by
  apply Codes.branch (P:=fun i => k i = 0) (fk.eq (.const S 0))
  · intro T r h hr
    apply replaceDepth (n:=fun _ => 0) hr
    simp only [collectCode]
    exact (y.pull h).base (c:=c) (q.pull h) (L.pull h) (fm.pull h) (fp.pull h) (fun i => hp (r i))
  intro T r h hr
  have J' := (fk.pull h).sub (.const T 1)
  have W := (tk.pull h.toOver).le (fun i => Nat.sub_le (k (r i)) 1)
  have H (i : T) : k (r i) = k (r i)-1+1 := by specialize hr i; omega
  have R := (y.pull h).tree (c:=c) (q.pull h) (L.pull h) (fp.pull h) (fun i => hp (r i)) J' W
  have V := (y.pull h).layer (c:=c) (q.pull h) (L.pull h) (fm.pull h) (fp.pull h)
    (fun i => hp (r i)) J' W R
  exact replaceDepth (n:=fun i => k (r i)-1+1) H V

theorem gather (y : Reduction S R x C) (q : HasGraph S c.net.reader) (H : Packed S l)
    (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p) (fj : FastNat S J) (tj : Tiny S J)
    (hp : ∀ i, 0 < p i) (hj : ∀ i, 0 < J i) (hm : ∀ i, m i ≤ J i*Select.slots (p i))
    (ha : ∀ i, a i+b i+g i ≤ L i*p i) :
    Codes S (fun i => Gather.generate (R i) c (l i) (x i) (C i) (hp i) (hj i) (hm i) (ha i)) := by
  unfold Gather.generate
  apply Codes.weaken
  exact y.collect (c:=c) q H fm fp hp (fj.duplicateHeight fp tp) (tj.duplicateHeight tp)

end Reduction

end UnitaryQFT.Preprocessing.Wired.Printer
