import UnitaryQFT.Encoding.Random

/-! The three groups in Appendix J. Each group is encoded separately.
The mask bits for group i contribute only to the lower half of group
i+1, with indices taken modulo three. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

variable {R O : Type} [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O] {d : ℕ}

abbrev Group (R : Type) := Bool × R
abbrev ThreeRows (O : Type) := O ⊕ O ⊕ O

def includeGroup (i : Fin 3) : Group R ↪ Groups R :=
  ⟨fun j => (i,j),by intro a b h; exact (Prod.mk.inj h).2⟩

def part (A : Matrix O (Group R) ℤ) (i : Fin 3) :=
  A * (padding (includeGroup i))ᵀ

def allGroups (A : Matrix O (Group R) ℤ) :=
  stack (part A 0) (stack (part A 1) (part A 2))

def repeatNext (p : O → R) : ThreeRows O → Groups R :=
  Sum.elim (fun o => (1,true,p o))
    (Sum.elim (fun o => (2,true,p o)) (fun o => (0,true,p o)))

omit [DecidableEq O] [Fintype O] in
theorem part_apply (A : Matrix O (Group R) ℤ) (i : Fin 3) (x : Groups R → ℤ) :
    part A i *ᵥ x = A *ᵥ (fun j => x (i,j)) := by
  rw [part,← mulVec_mulVec]
  congr 1
  funext j
  simp [mulVec,dotProduct,padding,ite_mul,includeGroup]

omit [DecidableEq O] in
theorem allGroups_cost {A : Matrix O (Group R) ℤ} (h : Both A d) :
    Both (allGroups A) (3*(Fintype.card (Group R)+d)+2*Fintype.card (Groups R)) := by
  have hp (i : Fin 3) : Both (part A i) (Fintype.card (Group R)+d) := by
    have hu := both_padding (includeGroup (R := R) i)
    exact Both.seq ⟨hu.2, by rw [transpose_transpose]; exact hu.1⟩ h
  exact ((hp 0).pair ((hp 1).pair (hp 2))).mono (by omega)

def cyclic (R O : Type) [Fintype R] [Fintype O] [Nonempty R] (i : O) : R :=
  (Fintype.equivFin R).symm
    ⟨(Fintype.equivFin O i).val % Fintype.card R, Nat.mod_lt _ Fintype.card_pos⟩

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {α : ℝ} {C : ℕ}

omit [DecidableEq I] [DecidableEq K] [DecidableEq R] in
theorem groups_nonempty [Nonempty I] {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
    (h : Codes α C G H E) : Nonempty R := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hu : supp 1 (fun _ : I ⊕ I => (1:ℤ)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨Sum.inl i,by norm_num [supp]⟩
  have hp := h.group_distance _ hu
  obtain ⟨j,_⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hp)
  exact ⟨j.2.2⟩

/-- Uniform linear bound on the gate count and temporary qubits for
all six vectors, including the coherent choice of the skew matrix. -/
theorem grouped_gates [Nonempty I] {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
    (h : Codes α C G H E) {A : Matrix O (Group R) ℤ}
    (ha : Both A (d*Fintype.card (Group R))) (hl : Fintype.card O ≤ d*Fintype.card (Group R))
    (p : O → R) (s k : ℕ) :
    let b := 50000 * (d+1) * C * Fintype.card I * (s+1)
    Gates 3 (move (write (selected (s := s) (k := k)
      G H (allGroups A) (repeatRows (repeatNext p)) E))) b b := by
  have hc := random_gates h.group_cost h.extra_cost (allGroups_cost ha)
    (repeat_both (repeatNext p)) s k
  refine hc.mono ?_ ?_ <;> clear hc
  all_goals
    let N := (d+1)*C*Fintype.card I
    have hm := h.groups_size
    have hi := h.input_size
    have hk := h.extra_size
    have hn : C*Fintype.card I ≤ N := by
      unfold N
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    have hpos : 1 ≤ Fintype.card I := Fintype.card_pos
    have hm' : Fintype.card (Groups R) = 3*Fintype.card (Group R) := by
      simp [Group,Groups]
    have hd : d * Fintype.card (Group R) ≤ N := by
      unfold N
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [randomCost,extraCost,shiftCost,skewCost,writeCost,ThreeRows,Fintype.card_sum]
    rw [show 50000*(d+1)*C*Fintype.card I = 50000*N by unfold N; ring]
    have bound : 2*(Fintype.card I+Fintype.card (Groups R)+Fintype.card K)*s ≤ 6*N*(s+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine le_trans (Nat.add_le_add bound (Nat.mul_le_mul
      (show _ ≤ 200*N from ?_) (show addBudget s ≤ 185*(s+1) by unfold addBudget; omega))) ?_
    · omega
    · nlinarith

end UnitaryQFT.Encoding
