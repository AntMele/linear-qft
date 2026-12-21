import UnitaryQFT.Encoding.Shrink
import UnitaryQFT.Encoding.SparseLayout

/-! The cutoff is independent of the word width and of the input.
The same choices of parameters give the required comparison lengths
for every support, including the last padded group. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse

variable {I R O K : Type} [Fintype I] [Fintype R] [Fintype O] [Fintype K]
  {α η : ℝ} {d C k s a r : ℕ} {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}

theorem layout_room {M : ℕ} (hα : 0 < α) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ r) (ha : a ≤ s) (hm : M ≤ 4*C*r) :
    (a + ceilGroups M k + 4*k*Batch.cutoff (subrate α k) r + 2)*k ≤ (4*C+10)*r := by
  let t := Batch.cutoff (subrate α k) r
  have hn : ceilGroups M k * k ≤ 4*C*r+k := (Nat.div_mul_le_self _ _).trans (by omega)
  have hk' : k ≤ r := (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*s)).trans hr
  have htt : (t:ℝ) ≤ 1/(k:ℝ)^2*r :=
    (Nat.floor_le (by unfold subrate; positivity : 0 ≤ subrate α k * (r:ℝ))).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at htt
  have ht : t*k^2 ≤ r := by exact_mod_cast htt
  nlinarith [Nat.mul_le_mul_right k ha]

variable [Nonempty I] [Nonempty R] [DecidableEq K] [DecidableEq R]
  [DecidableEq O] {A : Matrix O (Group R) ℤ}

def panelCount (R K : Type) [Fintype R] [Fintype K] (k : ℕ) :=
  ceilGroups (Sparse.length (Groups R) (Groups R) K) k

omit [DecidableEq O] [DecidableEq K] in
theorem panel_room (hc : Codes α C G H E) (hdist : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R))
    (hα : 0 < α) (hη : 0 < η) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : (((4*C+10)*(2*d) : ℕ) : ℝ) * 3 ≤ η*α*k)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) (ha : a ≤ s)
    {S : Finset (Groups R)} (hne : S ≠ ∅) :
    a + panelCount R K k + 4*k*Batch.cutoff (subrate α k) (Fintype.card I) + 2 ≤
      (occupied A S).card := by
  have hm : Sparse.length (Groups R) (Groups R) K ≤ 4*C*Fintype.card I := by
    have := hc.groups_size
    have := hc.extra_size
    unfold Sparse.length
    rw [mul_assoc]
    omega
  have ht := layout_room hα hk hs hr ha hm
  have hdim := dimension hc
  have hh := occupied_size hdist hl hne
  unfold panelCount
  generalize a+ceilGroups _ k+4*k*_+2 = z at ht ⊢
  have ht' : (z:ℝ)*k ≤ (4*(C:ℝ)+10)*Fintype.card I := by exact_mod_cast ht
  push_cast at he hh
  suffices (z:ℝ) * ((2*d:ℝ)*3*k) ≤ (occupied A S).card * ((2*d:ℝ)*3*k) by
    exact_mod_cast le_of_mul_le_mul_right this (by positivity)
  calc
    _ = (z*k)*(2*(d:ℝ))*3 := by ring
    _ ≤ ((4*C+10)*(Fintype.card I:ℝ))*(2*d)*3 := by gcongr
    _ = ((4*(C:ℝ)+10)*(2*d)*3)*Fintype.card I := by ring
    _ ≤ (η*α*k)*Fintype.card I := by gcongr
    _ = η*(α*Fintype.card I)*k := by ring
    _ ≤ η*(3*(Fintype.card (Group R):ℝ))*k := by gcongr
    _ = η*Fintype.card (Group R)*3*k := by ring
    _ ≤ ((occupied A S).card:ℝ)*(2*d)*3*k := by gcongr
    _ = _ := by ring

end UnitaryQFT.Encoding
