import UnitaryQFT.Order.Headers

/-! Word windows, concatenation and splitting an address are fixed wire maps. Out-of-range positions in the input word read zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}


def window (w d : ℕ) (x : Word s) : Word w := ↑(x.val / 2^d)

def windowWires (s w d : ℕ) : Read (Word s) (Word w) := fun j =>
  if h : j.val+d < s then .inr ⟨j.val+d,h⟩ else .inl false

theorem window_reads (s w d : ℕ) : Reads (windowWires s w d) (window w d) := by
  intro x j
  change Fin w at j
  change bit (window w d x) j.val = _
  rw [window,bit_cast _ j.isLt,Nat.testBit_div_two_pow]
  by_cases h : j.val+d < s
  · simp only [windowWires,dif_pos h,Sum.elim_inr];rfl
  · simp only [windowWires,dif_neg h,Sum.elim_inl]
    exact bit_high x (not_lt.mp h)

def upper (q w : ℕ) (x : Word (q+w)) := window q w x
def lower (q w : ℕ) (x : Word (q+w)) : Word w := x.val

@[simp] theorem high (x : Word q) (y : Word w) : upper q w (joinWord x y) = x := by
  rw [upper,window,join_high,ZMod.natCast_zmod_val]

@[simp] theorem low (x : Word q) (y : Word w) : lower q w (joinWord x y) = y := by
  apply ZMod.val_injective
  rw [lower,ZMod.val_natCast,join_low]

@[simp] theorem join (x : Word (q+w)) :
    joinWord (upper q w x) (lower q w x) = x := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (joinEquiv q w).surjective x
  simp only [join_apply,high,low]

theorem upper_val (x : Word (q+w)) : (upper q w x).val = x.val / 2^w := by
  conv_rhs => rw [← join x,join_high]

theorem lower_val (x : Word (q+w)) : (lower q w x).val = x.val % 2^w :=
  ZMod.val_natCast _ _

end Select

end UnitaryQFT.Preprocessing.Wired
