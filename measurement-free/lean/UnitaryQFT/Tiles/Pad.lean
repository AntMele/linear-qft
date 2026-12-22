import UnitaryQFT.Tiles.Compose

/-! Split a list of products into equal batches. Padding the last batch by zero arguments changes no phase. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}


abbrev ListOf (m w : ℕ) := Fin m → Shift w

def pins (m w : ℕ) := Order.arr (bothOrder w) m

def entry (z : ListOf m w) (i : ℕ) : Shift w :=
  if e : i < m then z ⟨i,e⟩ else (0,0)

def extract (r i : ℕ) (z : ListOf m w) : Batch.Input (Fin r) w :=
  (fun j => (entry z (i*r+j.val)).1,fun j => (entry z (i*r+j.val)).2)

def select (r i m w : ℕ) : Read (ListOf m w) (Batch.Input (Fin r) w)
  | .inl (j,t) => if h : i*r+j.val < m then .inr (⟨i*r+j.val,h⟩,.inl t) else .inl false
  | .inr (j,t) => if h : i*r+j.val < m then .inr (⟨i*r+j.val,h⟩,.inr t) else .inl false

theorem read (r i m w : ℕ) : Reads (select r i m w) (extract r i) := by
  rintro z (⟨j,t⟩|⟨j,t⟩)
  · change atBit (entry z (i*r+j.val)).1 t = _
    by_cases he : i*r+j.val < m
    · simp only [select,entry,dif_pos he];rfl
    · simp only [select,entry,dif_neg he];change atBit (0:Word w) t = false;simp [at_word,bit]
  · change atBit (entry z (i*r+j.val)).2 t = _
    by_cases he : i*r+j.val < m
    · simp only [select,entry,dif_pos he];rfl
    · simp only [select,entry,dif_neg he];change atBit (0:Word w) t = false;simp [at_word,bit]

noncomputable section

def pulse (z : Shift w) := χ (z.1*z.2)
def phases (z : ListOf m w) := ∏ j, pulse (z j)

theorem padded (z : ListOf m w) (hn : m ≤ n) :
    (∏ j ∈ range n, pulse (entry z j)) = phases z := by
  rw [← prod_subset (range_mono hn) (by
    intro i _ hi
    have := mt mem_range.mpr hi
    simp [entry,this,pulse])]
  rw [←Fin.prod_univ_eq_prod_range (fun j => pulse (entry z j))]
  simp [entry,phases]

theorem intervals (z : ListOf m w) (r k : ℕ) :
    (∏ i : Fin k, Batch.ideal (extract r i.val z)) =
      ∏ j ∈ range (k*r), pulse (entry z j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Nat.succ_mul, prod_range_add]
    simp only [Fin.coe_castSucc, Fin.val_last, ih]
    rw [Batch.ideal,dotProduct,χ_sum,←Fin.prod_univ_eq_prod_range
      (fun j => pulse (entry z (k*r+j))) r]
    rfl

theorem grouped (z : ListOf m w) (h : m ≤ k*r) :
    (∏ i : Fin k, Batch.ideal (extract r i.val z)) = phases z :=
  (intervals z _ _).trans (padded z h)

theorem unit (z : ListOf m w) : ‖phases z‖ = 1 := by
  simp [phases,pulse,norm_prod]

end

end Tiles

end UnitaryQFT.Preprocessing.Wired
