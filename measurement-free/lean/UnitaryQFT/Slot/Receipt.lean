import UnitaryQFT.Slot.Assemble

/-! Read the requested digits and ignore answers in unused slots. No condition is imposed on the table when a prior size test fails. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Reader (K p : ℕ) := Requests K p → Marks K

def Correct (t : Digits.Data) (s : ℕ) (f : Reader K p) :=
  ∀ z, ∑ i, Digits.load (z i) ≤ 2*2^p → ∀ i, f z i = target t s (z i)

abbrev Replies (K p : ℕ) := Count p × Marks K

def allUsed (x : Replies K p) : Bool :=
  decide (∀ i : Fin K, i.val < x.1.val → x.2 i = true)

def hits (f : Reader K p) (x : Query K p) := allUsed (x.2.1,f (ask x))

theorem hits_iff {f : Reader K p} (hf : Correct t s f) (x : Query K p)
    (hk : x.1.1.val+1 ≤ K) (hn : x.2.1.val ≤ K)
    (hq : required x.1 ≤ 2^p) (hp : positions x.2 ≤ 2^p) :
    hits f x = true ↔ matchesAll t s (front hk x.1.2) (front hn x.2.2) := by
  have hc : ∑ i, Digits.load (ask x i) ≤ 2*2^p := (load_bound x).trans (by omega)
  simp only [hits,allUsed,decide_eq_true_eq,hf _ hc,matchesAll]
  constructor
  · intro h i
    rw [←asks]
    exact h _ i.isLt
  · intro h i hi
    have := h ⟨i.val,hi⟩
    rwa [←asks] at this

def oneCost (p : ℕ) := 7*width p+34000*(width p+1)+6+99

def one (p : ℕ) (i : Fin K) : Code
    (fun z : Replies K p => decide (z.1.val ≤ i.val) || z.2 i) (oneCost p) := by
  let c := (leConst (width p) i.val).pre (u:=@Prod.fst (Count p) (Marks K))
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (wordOrder _)
  let d := wire (A:=Replies K p) (Sum.inr (i,()))
  exact c.disj d

def allCost (K p : ℕ) := K*(9*oneCost p+34288)+34100

def allCode (K p : ℕ) : Code (allUsed (K:=K) (p:=p)) (allCost K p) := by
  let f := every (Index.fin K) (v:=fun i (z : Replies K p) =>
    decide (z.1.val ≤ i.val) || z.2 i) (one p)
  refine f.same ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [allUsed,decide_eq_true_eq,Bool.or_eq_true]
  exact forall_congr' fun i => by rw [or_iff_not_imp_left,not_le]

def hitCost (K p g : ℕ) := width p+K+
  (6*width p + (K*(1+(p+(2+p))) + askCost K p + g)) + allCost K p

@[inline] def hitCode {f : Reader K p} (c : Code f n) :
    Code (hits f) (hitCost K p n) := by
  let h := Code.read (r:=fun j => .inr (.inr (.inl j))) (f:=fun z : Query K p => z.2.1)
    (fun _ _ => rfl) (wordOrder (width p))
  let a := (askCode K p).thenDo (arr (cellOrder p) K) c
  exact (h.both a).thenDo (joinOrder (wordOrder _) (lineOrder K)) (allCode K p)

end Slot

end UnitaryQFT.Preprocessing.Wired
