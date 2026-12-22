import UnitaryQFT.Unary.Build

/-! Check the requested number of low bits for zero. We use a single mask over the whole random register. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Unary

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a K P : ℕ}


open Sampling

def hit (z : Marks n × Word n) (i : Fin n) := z.1 i && bit z.2 i.val

theorem clear (x : Word b) (y : Word (2^b)) :
    (∀ i, hit (initial x,y) i = false) ↔ silent x.val y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < x.val
    · simpa only [Nat.zero_testBit] using h ⟨i,hi.trans (ZMod.val_lt x)⟩
    · simp [hi]
  · intro h i
    change y.val % 2^x.val = 0 at h
    have hh := congrArg (fun v => Nat.testBit v i.val) h
    simpa [Nat.testBit_mod_two_pow,initial,hit,bit] using hh

def noHit (n : ℕ) :
    Code (fun z : Marks n × Word n => decide (∀ i, hit z i = false))
      (n*(9*51+34108)+34100) := by
  let c (i : Fin n) := wire (A:=Marks n × Word n) (Sum.inl (i,()))
  let f (i : Fin n) := wire (A:=Marks n × Word n) (Sum.inr i)
  exact (noneSet (Index.fin n) (v:=fun i z => hit z i)
    (fun i => (c i).meet (f i))).same (fun _ => decide_eq_decide.mpr Iff.rfl)

abbrev Request (b : ℕ) := Word b × Word (2^b)
def zerosCode (b : ℕ) : Code (fun z : Request b => decide (silent z.1.val z.2))
    (90000*2^b) := by
  let a := (mask b).pre (u:=@Prod.fst (Word b) (Word (2^b)))
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (wordOrder b)
  let d := Code.read (r:=fun j => Sum.inr (Sum.inr j))
    (f:=@Prod.snd (Word b) (Word (2^b))) (fun _ _ => rfl) (wordOrder (2^b))
  let t := (a.both d).thenDo (joinOrder (lineOrder (2^b)) (wordOrder (2^b))) (noHit (2^b))
  refine (t.same ?_).weaken (by have := Nat.lt_two_pow_self (n:=b); omega)
  exact fun z => decide_eq_decide.mpr (clear z.1 z.2)

abbrev Run (b : ℕ) := Word b × Test (2^b)

def passCode (b : ℕ) : Code (fun z : Run b => decide (passed z.1.val z.2))
    (400000*2^b) := by
  let a := ((isZero 6).inv).pre (u:=fun z : Run b => z.2.1)
    (r:=fun j => .inr (.inr (.inl j))) (fun _ _ => rfl) (wordOrder 6)
  let d := (zerosCode b).pre (u:=fun z : Run b => (z.1,z.2.2))
    (r:=Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr (.inr j))))
    (by rintro _ (i|i) <;> rfl) (joinOrder (wordOrder b) (wordOrder (2^b)))
  refine ((a.meet d).same ?_).weaken (by have := Nat.lt_two_pow_self (n:=b);omega)
  intro z
  exact Bool.eq_iff_iff.mpr (by simp [passed])

end Unary

end UnitaryQFT.Preprocessing.Wired
