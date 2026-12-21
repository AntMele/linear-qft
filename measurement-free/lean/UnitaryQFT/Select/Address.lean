import UnitaryQFT.Select.Digit

/-! Split the address into a block number and a within-block offset. The circuit also works on shorter strings, with the convention that missing digits are zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


abbrev Input (s m p : ℕ) := Word s × Addresses m p

def extract (z : Input s m p) (i : Fin m) :=
  bit z.1 (z.2 i).val

def highInput (q d : ℕ) (z : Input s m (q+d)) : Source m q (2^d) :=
  (fun i => upper q d (z.2 i),fun j => window (2^d) (j.val*2^d) z.1)

def lows (q d : ℕ) (z : Input s m (q+d)) : Addresses m d :=
  fun i => lower q d (z.2 i)

theorem extracted (q d : ℕ) (z : Input s m (q+d)) :
    digit (lows q d z,readList (highInput q d z)) = extract z := by
  funext i
  let x := z.2 i
  change bit (window (2^d) ((upper q d x).val * 2^d) z.1) (lower q d x).val =
    bit z.1 x.val
  rw [window,bit_cast _ (ZMod.val_lt _),Nat.testBit_div_two_pow,add_comm (lower q d x).val]
  exact congrArg (fun a => Nat.testBit z.1.val a)
    ((join_val (upper q d x) (lower q d x)).symm.trans (congrArg ZMod.val (join x)))

def highCode (s m q d : ℕ) :
    Code (highInput (s:=s) (m:=m) q d) (6*(m*q+2^q*2^d)) := by
  let r : Read (Input s m (q+d)) (Source m q (2^d)) :=
    Sum.elim (fun p => .inr (.inr (p.1,⟨p.2.val+d,by have := p.2.isLt;omega⟩)))
      (fun p => Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))
        (windowWires s (2^d) (p.1.val*2^d) p.2))
  refine Code.read (r:=r) ?_ (joinOrder (arr (wordOrder q) m) (arr (wordOrder (2^d)) (2^q)))
  rintro z (⟨i,p⟩|⟨i,p⟩)
  · change bit (window q d (z.2 i)) p.val = bit (z.2 i) (p.val+d)
    rw [window,bit_cast _ p.isLt,Nat.testBit_div_two_pow];rfl
  · have hh := window_reads s (2^d) (i.val*2^d) z.1 p
    change atBit (window (2^d) (i.val*2^d) z.1) p = _
    rw [hh]
    simp only [r,Sum.elim_inr]
    cases windowWires s (2^d) (i.val*2^d) p <;> rfl

def lowCode (s m q d : ℕ) :
    Code (lows (s:=s) (m:=m) q d) (6*(m*d)) := by
  refine Code.read (r:=fun j => Sum.inr (Sum.inr
    (j.1,⟨j.2.val,by have := j.2.isLt;omega⟩))) ?_ (arr (wordOrder d) m)
  rintro z ⟨i,j⟩
  change bit (lower q d (z.2 i)) j.val = bit (z.2 i) j.val
  rw [lower,bit_cast _ j.isLt];rfl

end Select

end UnitaryQFT.Preprocessing.Wired
