import LinearQFT.Circuit.Inputs

/-!
A destructive measurement of a register. Each bit is read by a one-qubit
circuit followed by a computational measurement. A gate can depend only
on earlier outcomes. The order and the matching of input and output wires
are explicit. Orthogonality follows by considering the first differing bit.
-/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Finset

structure Readout (P : ℕ) {A : Type} [Reg A] (V : Sq A) (g : ℕ) where
  wire : Equiv.Perm (Pos A)
  time : Pos A → ℕ
  gate : A → Pos A → Sq Bool
  cost : ∀ t i, Gates P (gate t i) g 0
  causal : ∀ t s i, (∀ j, time j < time i → atBit t j = atBit s j) → gate t i = gate s i
  row : ∀ t x, V t x = ∏ i, gate t i (atBit t i) (atBit x (wire i))

namespace Readout
variable {A B : Type} [Reg A] [Reg B] {P g a m : ℕ} {V : Sq A} {U : Sq B}

def ordered (R : Readout P V g) : A ≃ (Pos A → Bool) :=
  Reg.enc.trans (Equiv.arrowCongr R.wire.symm (Equiv.refl Bool))

theorem ordered_bit (R : Readout P V g) (x : A) (i : Pos A) :
    R.ordered x i = atBit x (R.wire i) := rfl

theorem firstDifference (R : Readout P V g) {x y : A} (h : x ≠ y) :
    ∃ i, atBit x i ≠ atBit y i ∧ R.gate x i = R.gate y i := by
  let S := univ.filter (fun i => atBit x i ≠ atBit y i)
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp (mt bit_ext h)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S R.time hn
  refine ⟨i,(mem_filter.mp hi).2,R.causal x y i ?_⟩
  intro j hj
  by_contra he
  exact hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,he⟩))

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
theorem overlap (R : Readout P V g) (s t : A) :
    (V * Vᴴ) s t = ∏ i, (R.gate s i * (R.gate t i)ᴴ) (atBit s i) (atBit t i) := by
  rw [Matrix.mul_apply]
  let f (i : Pos A) (z : Bool) :=
    R.gate s i (atBit s i) z * star (R.gate t i (atBit t i) z)
  calc
    _ = ∑ x : Pos A → Bool, ∏ i, f i (x i) := by
      apply Fintype.sum_equiv R.ordered
      intro x
      simp only [f, conjTranspose_apply, R.row, ordered_bit, star_prod, prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum f]
      simp only [f, Matrix.mul_apply, conjTranspose_apply]

theorem gram (R : Readout P V g) : Vᴴ * V = 1 := by
  apply Matrix.mul_eq_one_comm.mp
  ext s t
  rw [R.overlap, Matrix.one_apply]
  have hid (s : A) (i : Pos A) : R.gate s i * (R.gate s i)ᴴ = 1 :=
    Matrix.mul_eq_one_comm.mp (R.cost s i).iso.gram
  split_ifs with h
  · subst t; simp [hid]
  · obtain ⟨i,hi,he⟩ := R.firstDifference h
    apply prod_eq_zero (mem_univ i)
    rw [he, hid, Matrix.one_apply, if_neg hi]

theorem iso (R : Readout P V g) : IsIso V := isIso_gram _ R.gram

def computational (P : ℕ) (A : Type) [Reg A] [DecidableEq A] :
    Readout P (1 : Sq A) 0 where
  wire := Equiv.refl _
  time := fun _ => 0
  gate := fun _ _ => 1
  cost := fun _ _ => Gates.skip
  causal := fun _ _ _ _ => rfl
  row t x := by
    change (1 : Sq A) t x = ∏ i, (1 : Sq Bool) (atBit t i) (atBit x i)
    by_cases h : t = x
    · subst x; simp
    · obtain ⟨i,hi⟩ := not_forall.mp (mt bit_ext h)
      rw [Matrix.one_apply, if_neg h]
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hi])

def raise (R : Readout P V g) (h : g ≤ a) : Readout P V a where
  wire := R.wire
  time := R.time
  gate := R.gate
  cost s i := (R.cost s i).mono h le_rfl
  causal := R.causal
  row := R.row

def right (R : Readout P U g) (A : Type) [Reg A] [DecidableEq A] :
    Readout P (onRight A U) g where
  wire := Equiv.sumCongr (Equiv.refl _) R.wire
  time := Sum.elim (fun _ => 0) R.time
  gate t := Sum.elim (fun _ => 1) (R.gate t.2)
  cost t i := by
    cases i with
    | inl => exact Gates.skip.mono (Nat.zero_le _) le_rfl
    | inr i => exact R.cost _ i
  causal t s i h := by
    cases i with
    | inl => rfl
    | inr i => exact R.causal _ _ i (fun j hj => h (Sum.inr j) hj)
  row t x := by
    rcases t with ⟨t,s⟩
    rcases x with ⟨x,y⟩
    rw [onRight_apply]
    change _ = ∏ i : Pos A ⊕ Pos B, _
    rw [Fintype.prod_sum_type]
    change _ = (∏ i, (1 : Sq Bool) (atBit t i) (atBit x i)) *
      ∏ j, R.gate s j (atBit s j) (atBit y (R.wire j))
    have hr := (computational P A).row t x
    change (1 : Sq A) t x = ∏ i, (1 : Sq Bool) (atBit t i) (atBit x i) at hr
    rw [← hr, ← R.row, Matrix.one_apply, ite_mul, one_mul, zero_mul]

def array (R : Readout P V g) (m : ℕ) :
    Readout P (parallel (fun _ : Fin m => V)) g where
  wire := Equiv.prodCongr (Equiv.refl _) R.wire
  time i := R.time i.2
  gate t i := R.gate (t i.1) i.2
  cost t i := R.cost _ _
  causal t s i h := R.causal _ _ _ (fun j hj => h (i.1,j) hj)
  row t x := by
    change (∏ i, V (t i) (x i)) = ∏ i : Fin m × Pos A,
      R.gate (t i.1) i.2 (atBit (t i.1) i.2) (atBit (x i.1) (R.wire i.2))
    rw [Fintype.prod_prod_type]
    simp only [R.row]

end Readout
end LinearQFT.Circuit
