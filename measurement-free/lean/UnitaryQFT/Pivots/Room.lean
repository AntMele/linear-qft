import UnitaryQFT.Pivots.Eligible
import UnitaryQFT.Pivots.Residue

/-! For each nonempty support the number of adjustable rows pays for the index, the group flags and the enabled literals. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}


variable {α η : ℝ} {C k : ℕ} {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
  {A : Matrix O (Encoding.Group R) ℤ} (p : Route O R d)

theorem occupied_bound (hdist : Distance η A)
    {S : Finset (Groups R)} (hne : S ≠ ∅) :
    η * Fintype.card (Encoding.Group R) ≤
      ((p.tripled.rows (eligible A) S).card*d : ℕ) := by
  have hp : 0 < Batch.wt (fun v => plane 0 S (firstGroup S,v)) := by
    obtain ⟨v,hv⟩ := first_occupied hne
    exact card_pos.mpr ⟨v,by simp [plane,hv]⟩
  refine (hdist _ hp).trans ?_
  rw [rows_eq,card_image_of_injective _ (next_inj _)]
  exact_mod_cast p.load (hits A S)

omit [DecidableEq I] [DecidableEq K] in
theorem room [Nonempty I] (hc : Codes α C G H E) (hdist : Distance η A)
    (hα : 0 < α) (hη : 0 < η) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : (((4*C+10)*d : ℕ) : ℝ)*3 ≤ η*α*k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) (ha : a ≤ s)
    {S : Finset (Groups R)} (hne : S ≠ ∅) :
    a + panelCount R K k + 4*k*Batch.cutoff (subrate α k) (Fintype.card I) + 2 ≤
      (p.tripled.rows (eligible A) S).card := by
  have hm : Sparse.length (Groups R) (Groups R) K ≤ 4*C*Fintype.card I := by
    have := hc.groups_size
    have := hc.extra_size
    unfold Sparse.length
    rw [mul_assoc]
    omega
  have ht := layout_room hα hk hs hr ha hm
  have hdim := Encoding.dimension hc
  have hh := occupied_bound p hdist hne
  unfold panelCount
  generalize a+ceilGroups _ k+4*k*_+2 = z at ht ⊢
  have ht' : (z:ℝ)*k ≤ (4*(C:ℝ)+10)*Fintype.card I := by exact_mod_cast ht
  push_cast at he hh
  suffices (z:ℝ) * ((d:ℝ)*3*k) ≤ (p.tripled.rows (eligible A) S).card * ((d:ℝ)*3*k) by
    exact_mod_cast le_of_mul_le_mul_right this (by positivity)
  calc
    _ = (z*k)*(d:ℝ)*3 := by ring
    _ ≤ ((4*C+10)*(Fintype.card I:ℝ))*d*3 := by gcongr
    _ = ((4*(C:ℝ)+10)*d*3)*Fintype.card I := by ring
    _ ≤ (η*α*k)*Fintype.card I := by gcongr
    _ = η*(α*Fintype.card I)*k := by ring
    _ ≤ η*(3*(Fintype.card (Encoding.Group R):ℝ))*k := by gcongr
    _ = η*Fintype.card (Encoding.Group R)*3*k := by ring
    _ ≤ ((p.tripled.rows (eligible A) S).card:ℝ)*d*3*k := by gcongr
    _ = _ := by ring

end Pivots

end UnitaryQFT.Preprocessing.Wired
