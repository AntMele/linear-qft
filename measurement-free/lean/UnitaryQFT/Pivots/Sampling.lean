import UnitaryQFT.Pivots.Widths

/-! The same fixed grouping works at every word width in the short transform. The measured-size bounds concern the generated circuit on all inputs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}


structure Ready (c : Choice r α η) (i : Index I) (s : ℕ) : Prop where
  rate : 0 < α
  distance : 0 < η
  nonempty : 0 < i.count
  word : 1 ≤ s
  large : c.group*(3*(Nat.clog 2 s+1)) ≤ i.count

variable (M : Matrices r i α η) (c : Choice r α η) (h : Ready c i s)

theorem index_le (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self (n:=s)).le

theorem sufficient (S : Finset (Row r i.count)) (hne : S ≠ ∅) :
    Nat.clog 2 s + panels r i.count c.group + 4*c.group*limit c.group i.count+2 ≤
      (occupiedBy M h.nonempty S).card ∧
    (occupiedBy M h.nonempty S).card ≤ (rowsOf r i.count).count := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by rw [i.card]; exact h.nonempty)
  have he := room (residues r h.nonempty) M.codes M.dist h.rate h.distance (slots_pos r)
    c.positive c.enough (s:=Nat.clog 2 s+1) (by omega) (by rw [i.card]; exact h.large)
    (Nat.le_succ _) hne
  rw [subrate,min_eq_right c.low,i.card] at he
  rw [panels_eq,limit_eq]
  exact ⟨he,(card_le_univ _).trans_eq (rowsOf r i.count).card⟩

abbrev Random (r : Reader) (n s k : ℕ) :=
  Raw (Nat.clog 2 s) (panels r n k) k (rowsOf r n).count

abbrev Output (r : Reader) (n s k : ℕ) := Selection (Nat.clog 2 s) (panels r n k) k

def sampleBudget (r : Reader) (n s k : ℕ) :=
  Code.samplerCost (Nat.clog 2 s) (panels r n k) k (rowsOf r n).count (rowBudget r n)

def sampleCode : Code (fun u : Random r i.count s c.group =>
    selector (gatherCells r i.count c.positive) s (limit c.group i.count)
      (occupiedBy M h.nonempty) u) (sampleBudget r i.count s c.group) :=
  Code.sampleKey (rowsOf r _) (rowsOf r _) (extraOrder r _) s _ _ _
    (capacity r i.count c.positive) (readRows M h.nonempty)
    (fun S hne _ => sufficient M c h S hne)

theorem sampler (V : Option (Term (Nat.clog 2 s) (Row r i.count) (Row r i.count)
    (Extra r i.count)) → ℂ) :
    let e := gatherCells r i.count c.positive
    let l := occupiedBy M h.nonempty
    let t := limit c.group i.count
    (∑ u : Random r i.count s c.group, value V (assignedTerm e (selector e s t l u))) =
      (2:ℂ)^Sparse.budget (Nat.clog 2 s) (panels r i.count c.group) c.group
        (rowsOf r i.count).count * ((3/4:ℂ) *
        (V none + ∑ x ∈ terms (Nat.clog 2 s) s t l (Extra r i.count),
          V (some x) / 2^(l x.2.1).card)) :=
  selector_mean _ s _ V (fun S hne _ => sufficient M c h S hne)

end Pivots

end UnitaryQFT.Preprocessing.Wired
