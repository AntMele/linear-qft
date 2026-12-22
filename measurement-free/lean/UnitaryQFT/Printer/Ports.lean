import UnitaryQFT.Printer.Layers
import UnitaryQFT.Printer.Weight
import UnitaryQFT.Compact.Schedule

/-! The printer visits the graph by source and port. It never searches a row of the incidence matrix for the destination of an edge. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Compact BitPlans
variable {S T U : Frame} {r : T → S} {m n d b k w : S → ℕ}
    {a : ∀ i, Ports (m i) (n i) (d i)}
    {R : S → ℝ} {j : ∀ i, Fin (m i)} {x : ∀ i, Fin (d i)}

structure Access (S : Frame) {m n d : S → ℕ} (a : ∀ i, Ports (m i) (n i) (d i)) : Prop where
  left : FastNat S m
  right : FastNat S n
  degree : FastNat S d
  address : Map S (fun i (z : Fin (m i) × Fin (d i)) => a i z.1 z.2)

theorem plan_mpr {A B : Type} [Reg A] [Reg B] [DecidableEq A] [DecidableEq B]
    {f f' : A → B} {u : ℕ} (h : Code f u = Code f' u) (c : Code f' u) (hf : f = f') :
    (Eq.mpr h c).plan = c.plan := by
  subst f'
  rfl

namespace Access

theorem pull (q : Access S a) (l : Along T S r) : Access T (fun i => a (r i)) :=
  ⟨q.left.pull l,q.right.pull l,q.degree.pull l,q.address.pull l⟩

theorem edge (q : Access S a) (t : Fast S j) (v : Fast S x) :
    Fast S (fun i => a i (j i) (x i)) := q.address.app (t.pair v)

theorem index (q : Access S a) : Indexing S (fun i => edgeOrder (m i) (d i)) :=
  (Indexing.fin q.left).prod (Indexing.fin q.degree)

theorem bitWire (t : Fast S j) (w : S → ℕ) :
    Map S (fun i => Compact.bitWire (w i) (j i)) := by
  constructor
  intro T r l x hx
  apply Fast.branch (P:=fun i => (x i).val = 0) (hx.val.eq (.const T 0))
  · intro U q h he
    simp only [Compact.bitWire,he,if_true]
    exact ((t.pull (l.comp h)).pair (Fast.trivial U)).inr _
  · intro U q h he
    simp only [Compact.bitWire,he]
    exact (Fast.constant U false).inl _

theorem count (q : Access S a) (v : FastNat S b)
    (h : ∀ i, (graph (a i)).Regular (d i)) :
    Codes S (fun i => countCode (b i) (a i) (h i)) := by
  unfold Codes countCode
  apply Plans.distribute v q.index q.address
  intro T r l j hj
  exact bitWire hj.fst _

theorem free (q : Access S a) (v : FastNat S b) (h : ∀ i, Valid (a i) (b i) (R i)) :
    Codes S (fun i => freeCode (a i) (b i) (h i)) := by
  unfold freeCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo (q.count v (fun i => (h i).regular)) _ ((Indexing.fin q.right).bits v)
    (q.right.mul v)
  apply Codes.vector (Indexing.fin q.right)
    (((FastNat.const S 7).mul v).add ((FastNat.const S 68100).mul v.succ))
  intro T r l j hj
  unfold Code.pre
  apply Codes.weaken
  apply Codes.thenDo _ (Codes.eqConst (v.pull l) (.const T 1)) (orderWord _) (v.pull l)
  unfold Codes Code.read
  apply Plans.fromRead (orderWord _) (v.pull l)
  exact ⟨fun z _ t => ((hj.pull z).pair t).inr _⟩

theorem pending (q : Access S a) (t : Fast S j) :
    Codes S (fun i => pendingCode (a i) (j i)) := by
  unfold pendingCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · exact Codes.wire ((t.pair (Fast.trivial S)).inl _)
  · apply Codes.noneSet (Indexing.fin q.degree) (.const S 6)
    intro T r l k hk
    exact Codes.wire ((((q.pull l).edge (t.pull l) hk).pair (Fast.trivial T)).inr _)

theorem test (q : Access S a) (t : Fast S j) (v : Fast S x) :
    Codes S (fun i => testCode (a i) (j i) (x i)) := by
  unfold testCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · apply Codes.meet
    · exact Codes.wire ((t.pair (Fast.trivial S)).inl _)
    · exact Codes.wire (((q.edge t v).pair (Fast.trivial S)).inr _)
  · apply Codes.noneSet (Indexing.fin q.degree) (.const S 6)
    intro T r l k hk
    apply Codes.branch (P:=fun i => k i < x (r i)) (hk.val.lt (v.pull l).val)
    · intro U s w he
      unfold Codes
      simp (disch:= (funext x; simp [he])) only [he,↓reduceDIte,plan_mpr]
      exact (Codes.wire (A:=fun i => Panel (m (r (s i))) (n (r (s i)))) ((((q.pull (l.comp w)).edge (t.pull (l.comp w)) (hk.pull w)).pair
        (Fast.trivial U)).inr _)).plan
    · intro U s w he
      unfold Codes
      simp (disch:= (funext x; simp [he])) only [he,↓reduceDIte,plan_mpr]
      exact (Codes.fixed (Fast.constant U false) (fun i => Panel (m (r (s i))) (n (r (s i))))).plan
end Access

end UnitaryQFT.Preprocessing.Wired.Printer
