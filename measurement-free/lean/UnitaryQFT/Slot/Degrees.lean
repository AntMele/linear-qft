import UnitaryQFT.Slot.Ordered

/-! The total slot count is the sum of one plus the degree over the active coefficients. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


def amountAt (z : Pick K p) (i : Fin K) :=
  if i.val ≤ z.1.val then (z.2 i).val+1 else 0

def required (z : Pick K p) := ∑ i, amountAt z i

theorem required_eq (z : Pick K p) (h : z.1.val+1 ≤ K) :
    required z = used (front h z.2) := by
  simp only [required,amountAt,←Nat.lt_succ_iff]
  rw [active_sum h (fun i => (z.2 i).val+1),sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,add_comm]
  rfl

theorem required_fits (hK : K ≤ 2^p) (z : Pick K p) : required z < 2^width p := by
  exact fits hK _ (fun i => by have := ZMod.val_lt (z.2 i);unfold amountAt;split <;> omega)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]

@[inline] def chooseWord {f : A → Word p} {v : A → Bool} (a : Code v n)
    (u : Code f m) (b : ℕ) (d : ℕ) :
    Code (fun z => (↑(if v z then (f z).val+d else 0):Word b))
      (n+m+p+2400*b+3) := by
  let c := (u.thenDo (wordOrder p) (liftWidth p b)).plus (number d b A)
  refine ((selectBy (wordOrder b) a c (number 0 b A)).same ?_).weaken (by omega)
  intro z
  cases h : v z <;> simp

def head (p : ℕ) (i : Fin K) :
    Code (fun z : Pick K p => decide (i.val ≤ z.1.val)) (35000*(p+1)) :=
  (((first p K).thenDo (wordOrder p) (ltConst p i.val)).inv.same
    (by intro z; exact Bool.eq_iff_iff.mpr (by simp))).weaken (by omega)

def price (p : ℕ) := 35000*(p+1) + 6*p + p + 2400*width p + 3

def amountCode (p : ℕ) (i : Fin K) :
    Code (fun z : Pick K p => (↑(amountAt z i):Count p)) (price p) :=
  (chooseWord (head p i) (get p i) (width p) 1).same (by intro z;simp [amountAt])

def requiredCode (K p : ℕ) : Code (fun z : Pick K p => (↑(required z):Count p))
    (cost K (price p) (width p)) :=
  (tally (f:=fun i (z : Pick K p) => (↑(amountAt z i):Count p)) (amountCode p)).same
    (fun z => tally_eq (amountAt z))

end Slot

end UnitaryQFT.Preprocessing.Wired
