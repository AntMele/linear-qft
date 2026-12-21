import UnitaryQFT.Encoding.Panel
import UnitaryQFT.Encoding.SparseDecoder
import UnitaryQFT.Synthesis.Local

/-! The pivot pattern is determined by the first nonempty group.
This file connects its fair-bit weights to the circuit resource bound. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {I R O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] {α η : ℝ} {a s d C k l q t : ℕ}
  {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ} {A : Matrix O (Group R) ℤ}

abbrev nextMap (R O : Type) [Fintype R] [Nonempty R] [DecidableEq R] [Fintype O] :=
  repeatRows (repeatNext (cyclic R O))

def CodesFor (α η : ℝ) (C d k : ℕ) (G H : Matrix (Groups R) I ℤ)
    (E : Matrix K (Groups R) ℤ) (A : Matrix O (Group R) ℤ) : Prop :=
  Codes α C G H E ∧ Distance η A ∧ Fintype.card O ≤ d * Fintype.card (Group R) ∧
  Batch.Both A (d * Fintype.card (Group R)) ∧ 0 < α ∧ 0 < η ∧ 1 ≤ d ∧ 1 ≤ k ∧
  (((4*C+10)*(2*d) : ℕ) : ℝ)*3 ≤ η*α*k

theorem systems :
    ∃ (α η : ℝ) (C d k : ℕ), 0 < subrate α k ∧ 0 < k ∧
    ∀ (I : Type) [Fintype I] [Nonempty I],
    ∃ (R K O : Type) (_ : Fintype R) (_ : Fintype K) (_ : Fintype O)
      (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ) (A : Matrix O (Group R) ℤ),
      CodesFor α η C d k G H E A := by
  classical
  obtain ⟨α,C,hα,h⟩ := codes_exist
  obtain ⟨η,d,hη,hh⟩ := linear_encoder
  obtain ⟨k,hk,hβ,he⟩ := subrate_rate hα hη (2*C+1) (d+1)
  refine ⟨α,η,C,d+1,k,hβ,hk,?_⟩
  intro I _ _
  obtain ⟨R,K,fr,fk,G,H,E,hc⟩ := h I
  letI : Nonempty R := groups_nonempty hc
  obtain ⟨O,fo,A,hl,ha,hd⟩ := hh (Group R)
  have he' := Nat.mul_le_mul_right (Fintype.card (Group R)) (Nat.le_succ d)
  refine ⟨R,K,O,fr,fk,fo,G,H,E,A,hc,hd,hl.trans he',ha.mono he',hα,hη,by omega,hk,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) he
  exact_mod_cast Nat.mul_le_mul_right (2*(d+1)) (by omega : 4*C+10 ≤ 3*(2*C+1)+8)

def len (I : Type) [Fintype I] (α : ℝ) (k : ℕ) :=
  Batch.cutoff (subrate α k) (Fintype.card I)

omit [DecidableEq I] in
theorem system_properties (hc : CodesFor α η C d k G H E A)
    (hs : 1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I) (ha : a ≤ s) :
    Codes (subrate α k) C G H E ∧
    Rare s (len I α k) K (allGroups A) (nextMap R O) (occupied A) ∧
    (∀ S : Finset (Groups R), S ≠ ∅ → S.card ≤ len I α k →
      a + panelCount R K k + 4*k*len I α k + 2 ≤ (occupied A S).card ∧
        (occupied A S).card ≤ Fintype.card (Groups R)) := by
  obtain ⟨hc,hdist,hl,_,hα,hη,hd,hk,he⟩ := hc
  refine ⟨smaller_cutoff hc (min_le_left _ _),
    enough_rows hc hdist hl hα hη hd hk ?_ hs hr,fun S hS _ =>
      ⟨panel_room hc hdist hl hα hη hd hk he hs hr ha hS,card_le_univ _⟩⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) he
  exact_mod_cast Nat.mul_le_mul_right (2*d) (by omega : 3*C+8 ≤ 4*C+10)

def capacity (C d : ℕ) := (6+3*d)*C

omit [DecidableEq I] [Nonempty I] [DecidableEq K] [DecidableEq O] in
theorem capacities (hc : CodesFor α η C d k G H E A) :
    let n := capacity C d * Fintype.card I
    C * Fintype.card I ≤ n ∧ Fintype.card (ThreeRows O) ≤ n ∧
      Batch.Both (allGroups A) n ∧ Batch.Both (nextMap R O) n := by
  intro n
  obtain ⟨h,_,hl,ha,_⟩ := hc
  have hh : Fintype.card (Groups R) = 3*Fintype.card (Group R) := by simp [Groups,Group]
  have hg := h.groups_size
  have hm := Nat.mul_le_mul_left d (show Fintype.card (Group R) ≤ C*Fintype.card I by omega)
  have he : n = 6*(C*Fintype.card I)+3*(d*(C*Fintype.card I)) := by unfold n capacity; ring
  have hu : Fintype.card (ThreeRows O) ≤ n := by simp only [ThreeRows,Fintype.card_sum]; omega
  exact ⟨by omega,hu,(allGroups_cost ha).mono (by omega),(repeat_both _).mono hu⟩

end UnitaryQFT.Encoding
