import UnitaryQFT.Select.Linear
import UnitaryQFT.Tiles.Mask

/-! Read one column of the multiplicity list at a time. All columns use the same short addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


abbrev Source (g K p q : ℕ) := (Fin g → Word q) × (Fin K → Word p)

def column (j : Fin p) (y : Fin K → Word p) : Word K :=
  ↑(Digits.fromBits K fun i => if h : i < K then bit (y ⟨i,h⟩) j.val else false)

theorem at_column (j : Fin p) (y : Fin K → Word p) (i : Fin K) :
    bit (column j y) i.val = bit (y i) j.val := by
  rw [column,bit_cast _ i.isLt,Digits.fromBits_bit _ i.isLt,dif_pos i.isLt]

def loadColumn (j : Fin p) : Code (fun z : Source g K p q => (column j z.2,z.1))
    (6*(K+g*q)) := by
  let r : Read (Source g K p q) (Select.Input K g q) :=
    Sum.elim (fun i => Sum.inr (Sum.inr (i,j))) (fun a => Sum.inr (Sum.inl a))
  refine Code.read (r:=r) ?_ (joinOrder (wordOrder _) (arr (wordOrder _) g))
  rintro z (i|a)
  · exact at_column j z.2 i
  · rfl

def pick (z : Source g K p q) (i : Fin g) : Word p :=
  if hi : (z.1 i).val < K then z.2 ⟨_,hi⟩ else 0

def slices (z : Source g K p q) (j : Fin p) (i : Fin g) :=
  bit (column j z.2) (z.1 i).val

theorem slice_eq (z : Source g K p q) (j : Fin p) (i : Fin g) :
    bit (pick z i) j.val = slices z j i := by
  unfold pick slices
  split
  · rename_i h
    exact (at_column j z.2 ⟨_,h⟩).symm
  · rename_i h
    rw [bit_high _ (not_lt.mp h)]
    simp [bit]

def merge (z : Fin p → Fin g → Bool) (i : Fin g) : Word p :=
  ↑(Digits.fromBits p fun j => if h : j < p then z ⟨j,h⟩ i else false)

theorem merge_slices (z : Source g K p q) : merge (slices z) = pick z := by
  funext i
  symm
  apply bit_ext
  intro j
  rw [at_word,at_word,merge,bit_cast _ j.isLt,Digits.fromBits_bit _ j.isLt,dif_pos j.isLt]
  exact slice_eq z j i

def price (c : Compact.Machine) (g K p q : ℕ) :=
  p*g+p*(9*(K+g*q+6*(K+g*q)+Select.factor c*2^q)+7*g)+6*(g*p)

def readWords (h : Select.allowance c*(g+1)*(q+2)^5 ≤ 2^q) :
    Code (pick (g:=g) (K:=K) (p:=p) (q:=q)) (price c g K p q) := by
  let j := flags (Index.fin g)
  let a := gather (Index.fin p) j (v:=fun k (z : Source g K p q) => slices z k)
    (fun k => (loadColumn k).thenDo (joinOrder (wordOrder _) (arr (wordOrder _) g))
      (Select.linear c K q g h))
  have hr : Reads (fun z : Fin g × Fin p => Sum.inr (z.2,(z.1,()))) (merge (g:=g) (p:=p)) := by
    rintro z ⟨i,k⟩
    change bit (merge z i) k.val = _
    rw [merge,bit_cast _ k.isLt,Digits.fromBits_bit _ k.isLt,dif_pos k.isLt];rfl
  exact (a.map hr (arr j p) (arr (wordOrder p) g)).same merge_slices

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
