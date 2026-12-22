import UnitaryQFT.Views.Generate

/-! One distinguished group receives all distant pairs. Every other group in the second half consists of padding and has amplitude zero whenever its multiplicity is positive. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


abbrev Counts (p : ℕ) := ListOf (groupsOf p) p
def special (p : ℕ) : Grp p := numbering p (.inr (origin p))
def locals (x : Counts p) : ListOf (intervalsOf p) p :=
  fun i => x (numbering p (.inl i))
def rest (x : Counts p) : ListOf (intervalsOf p) p :=
  fun i => x (numbering p (.inr i))
def far (x : Counts p) := values x (special p)
def padded (x : Counts p) : Prop :=
  ∀ i, i ≠ origin p → values (rest x) i = 0

def fits (x : Counts p) : Bool :=
  decide (degree x = degree (locals x) + far x ∧ far x ≤ globalSlots p)

theorem split (x : Counts p) : degree x = degree (locals x) + degree (rest x) := by
  rw [degree,←(numbering p).sum_comp (values x),Fintype.sum_sum_type]
  rfl

theorem locals_le (x : Counts p) : degree (locals x) ≤ degree x := by rw [split];omega

theorem padding (x : Counts p) : degree x = degree (locals x) + far x ↔ padded x := by
  rw [split,Nat.add_left_cancel_iff]
  change ∑ i, values (rest x) i = values (rest x) (origin p) ↔ _
  rw [←add_sum_erase _ _ (mem_univ (origin p))]
  simp only [add_eq_left,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_erase,
    mem_univ,and_true,padded]

theorem fits_iff (x : Counts p) : fits x = true ↔ padded x ∧ far x ≤ globalSlots p := by
  simp only [fits,decide_eq_true_eq,padding]

theorem ignore {x : Counts p} (h : ¬padded x) (u : BitPairs.Local p → ℂ) (v : ℂ) :
    weight (BitPairs.extend u v 0) x = 0 := by
  unfold padded at h
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  refine prod_eq_zero (mem_univ (numbering p (.inr i))) ?_
  rw [BitPairs.extend,Equiv.symm_apply_apply,Sum.elim_inr,if_neg hi]
  exact zero_pow hu

theorem main_product {x : Counts p} (h : padded x) (u : BitPairs.Local p → ℂ) (v : ℂ) :
    weight (BitPairs.extend u v 0) x = weight u (locals x) * v^far x := by
  rw [weight,←(numbering p).prod_comp,Fintype.prod_sum_type]
  simp only [BitPairs.extend,Equiv.symm_apply_apply,Sum.elim_inr,Sum.elim_inl]
  congr 1
  rw [prod_eq_single (origin p)]
  · rw [if_pos rfl];rfl
  · intro j _ hj
    rw [show values x (numbering p (.inr j)) = 0 from h j hj,pow_zero]
  · simp

end Distant

end UnitaryQFT.Preprocessing.Wired
