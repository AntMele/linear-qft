import UnitaryQFT.Small.Layout

/-! Every subword reads a fixed set of input bits or constants, with zeros outside the word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000

def fixedWord (r : ℕ) : Read (Source w t m) (Word d) :=
  fun i => .inl (r.testBit i.val)

def boundary (w h t m j : ℕ) : Read (Source w t m) (Bounds (14+2*t)) :=
  Sum.elim (Sum.elim (fixedWord (h*j)) (fixedWord (h*(j+1))))
    (Sum.elim (Sum.elim (fixedWord (128*h*j)) (fixedWord (128*h*(j+1))))
      (Sum.elim (fixedWord (lowCount w h j)) (fixedWord (32*w-32*h*j))))

theorem boundary_read (w h t m j : ℕ) :
    Reads (boundary w h t m j) (fun _ => limits w h t j) := by
  intro x i
  rcases i with (i|i)|(i|i)|(i|i) <;>
    simp only [boundary,limits,points,at_inl,at_inr,Sum.elim_inl,Sum.elim_inr,
      fixedWord,id_eq,at_word,bit_cast _ i.isLt]

def pick (T : Table w) (i : ℕ) : Bool := if h : i < 128*w then T ⟨i,h⟩ else false

def load (T : Table w) (h t m j : ℕ) : Read (Source w t m) (Slice w h t m) :=
  Sum.elim
    (Sum.elim (Sum.elim (fun p => .inr (.inr (.inr (.inl p))))
      (fun p => .inr (.inr (.inr (.inr (.inl p)))))) (boundary w h t m j))
    (Sum.elim (Sum.elim
      (fun i => Sum.map id (fun p => .inl (.inl p)) (address w (i.val+h*j)))
      (fun i => Sum.map id (fun p => .inl (.inr p)) (address w (i.val+h*j))))
      (Sum.elim (fun i => .inl (pick T (i.val+128*h*j)))
        (fun i => Sum.map id (fun p => .inr (.inr (.inr (.inr p))))
          (address (32*w) (i.val+32*h*j)))))

theorem pick_eq (u : Word (128*w)) (i : ℕ) :
    pick (w:=w) (bitsEquiv _ u) i = bit u i := by
  by_cases hi : i < 128*w
  · rw [pick,dif_pos hi];rfl
  · rw [pick,dif_neg hi,bit_high _ (by omega)]

theorem load_read (h t m j : ℕ) (u : Word (128*w)) :
    Reads (load (w:=w) (bitsEquiv _ u) h t m j) (inputs (w:=w) h j u) := by
  intro v i
  rcases i with ((i|i)|i)|(i|i)|i|i
  · rfl
  · rfl
  · exact boundary_read w h t m j v i
  · change bit (portion h j v.1.1) i.val = _
    rw [portion_bit _ _ i.isLt,address_read]
    simp only [load,Sum.elim_inr,Sum.elim_inl]
    cases address w (i.val+h*j) <;> rfl
  · change bit (portion h j v.1.2) i.val = _
    rw [portion_bit _ _ i.isLt,address_read]
    simp only [load,Sum.elim_inr,Sum.elim_inl]
    cases address w (i.val+h*j) <;> rfl
  · change bit (portion (128*h) j u) i.val = pick _ _
    rw [portion_bit _ _ i.isLt,pick_eq]
  · change bit (portion (32*h) j v.2.2.2.2) i.val = _
    rw [portion_bit _ _ i.isLt,address_read]
    simp only [load,Sum.elim_inr]
    cases address (32*w) (i.val+32*h*j) <;> rfl

end Small

end UnitaryQFT.Preprocessing.Wired
