import UnitaryQFT.Synthesis.Approx
import UnitaryQFT.Shifts.Uniform
import UnitaryQFT.Phases.Product

/-!
The subword transform in the appendix on word transforms.
Two simultaneous product layers suffice to twirl any number of equal-width
cores. We charge the full approximation error of each layer once.
-/

noncomputable section
namespace UnitaryQFT.Twirl
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {P r d g a : ℕ} {δ : ℝ} {A B : Type}

/-- Normalized trace against the exact transform on the subword. -/
def overlap (X : Sq (Word P)) : ℂ := ((qft P)ᴴ * X).trace / (2:ℂ)^P

def full (P : ℕ) : Angle P := fun x y => (x.val:ℝ) * y.val / 2^P

theorem full_phase (x y : Word P) : turn (full P x y) = χ (x*y) := by
  rw [full, ← Nat.cast_mul, ← χ_nat, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem full_matrix (P : ℕ) : retainedMatrix (full P) = qft P := by
  ext y x
  rw [retainedMatrix, of_apply, full_phase, qft_apply]

/-- No Taylor terms or residual factor are needed at the full phase. -/
theorem full_average (X : Sq (Word P)) :
    (∑ i, (↑(‖uniformShifts P i‖ ^ 2) : ℂ) • Taylor.localPart (full P) X i) =
      overlap X • qft P := by
  have he := averaging (full P) (fun _ _ => 0)
    (fun x y => by rw [add_zero,full_phase]) X
  rw [full_matrix] at he
  rw [overlap, ← he]
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, uniformShifts, pairKet, plus,
    norm_mul, mul_pow, norm_sc_sq, Fintype.sum_prod_type, Taylor.localPart,
    Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, shiftAverage, Matrix.of_apply,
    correctedPhase, add_zero, sub_zero, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg (full P x j), turn_add]
  simp only [Equiv.subRight_apply, show Equiv.addRight i x = x+i from rfl]
  push_cast
  ring

def copies (r : ℕ) (X : Sq A) : Sq (Fin r → A) := parallel (fun _ => X)

theorem copies_mul [Fintype A] (r : ℕ) (X Y : Sq A) :
    copies r (X * Y) = copies r X * copies r Y :=
  (parallel_mul (fun _ => X) (fun _ => Y)).symm

theorem copies_smul (r : ℕ) (z : ℂ) (X : Sq A) :
    copies r (z • X) = z^r • copies r X := by
  ext x y
  simp [copies, parallel, prod_mul_distrib]

theorem copies_adjoint (r : ℕ) (X : Sq A) :
    copies r Xᴴ = (copies r X)ᴴ := (parallel_adjoint _).symm

theorem copies_iso [Fintype A] [DecidableEq A] (r : ℕ) {X : Sq A} (h : IsIso X) :
    IsIso (copies r X) := parallel_iso fun _ => h

/-- Split the array into two arrays. This just permutes the wires. -/
def separate (r : ℕ) (A B : Type) :
    (Fin r → A × B) ≃ ((Fin r → A) × (Fin r → B)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem separate_wire (r : ℕ) (A B : Type) [Reg A] [Reg B] :
    Wiring (separate r A B) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ⟨(i,Sum.inl j), fun _ => rfl⟩
  · exact ⟨(i,Sum.inr j), fun _ => rfl⟩

theorem copies_left [DecidableEq B] (r : ℕ) (X : Sq A) :
    copies r (onLeft X B) = (onLeft (copies r X) (Fin r → B)).submatrix
      (separate r A B) (separate r A B) := by
  ext x y
  change (∏ i : Fin r, onLeft X B (x i) (y i)) =
    onLeft (copies r X) (Fin r → B)
      (fun i => (x i).1,fun i => (x i).2) (fun i => (y i).1,fun i => (y i).2)
  rw [onLeft_apply]
  split
  next h =>
    apply prod_congr rfl
    intro i _
    rw [onLeft_apply, if_pos (congrFun h i)]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [onLeft_apply, if_neg hi]

theorem copies_view (r : ℕ) (X : Sq A) (e : B ≃ A) :
    copies r (X.submatrix e e) = (copies r X).submatrix
      (Equiv.piCongrRight (fun _ => e)) (Equiv.piCongrRight (fun _ => e)) := rfl

/-- Product phases on corresponding words in two arrays. -/
def productLayer (P r : ℕ) : Sq (Batch.Input (Fin r) P) := diagonal Batch.ideal

theorem pair_array (P r : ℕ) :
    copies r (phasePair (full P)) = (productLayer P r).submatrix
      (separate r (Word P) (Word P)) (separate r (Word P) (Word P)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, parallel, phasePair, productLayer, Batch.ideal_product, full_phase, separate]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [submatrix_apply, productLayer, diagonal_apply, if_neg (fun h' => h ((separate r (Word P) (Word P)).injective h'))]
  exact prod_eq_zero (mem_univ i)
    (by rw [phasePair, diagonal_apply,if_neg hi] : phasePair (full P) (x i) (y i) = 0)
    (f := fun j => phasePair (full P) (x j) (y j))


variable [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]

theorem copies_hide {X : Sq (A × B)} (h : ApproxBlock (copies r X) g δ) :
    ApproxBlock (copies r (zeroBlock (init A (zeros B)) X)) (g + r * width B) δ := by
  have hh := (h.view (separate_wire r A B).symm).hide
  rw [width_array, Fintype.card_fin] at hh
  convert hh using 1
  ext x y
  rw [read_block, submatrix_apply, zeros_array]
  simp only [copies, parallel, of_apply, separate, Equiv.coe_fn_symm_mk, read_block]

/-- The basis of the work register is arbitrary. It is initialized and
discarded together with the two shift registers. -/
theorem one_block (U : Sq (Word P × B)) :
    zeroBlock (init (Word P) (zeros B))
      (zeroBlock (init (Word P × B) (zeros (Shift P)))
        (coherent (Taylor.sandwich (full P) U))) =
      overlap (zeroBlock (init (Word P) (zeros B)) U) • qft P := by
  rw [← full_average, ← coherent_sandwich_block, zeros_prod, zeros_word]
  simp only [zeroBlock, conjTranspose_mul, Matrix.mul_assoc]

/-- Compress all the auxiliary registers after twirling in parallel.
The r factors arise from the r independent pairs of shifts. -/
theorem hide_batch {U : Sq (Word P × B)}
    (h : ApproxBlock (copies r (coherent (Taylor.sandwich (full P) U))) g δ) :
    ApproxBlock ((overlap (zeroBlock (init (Word P) (zeros B)) U))^r • copies r (qft P))
      (g + r*(2*P) + r*width B) δ := by
  have hh := copies_hide (copies_hide h)
  rw [one_block, copies_smul, width_prod, width_word, ← two_mul] at hh
  exact hh

theorem batch_phase_input (B : Type) [Reg B] [Fintype B] [DecidableEq B]
    (hd : ApproxBlock (productLayer P r) d δ) :
    ApproxBlock (copies r (inputPhase (full P) B)) d δ := by
  rw [inputPhase_eq, copies_view, copies_left, pair_array]
  have h := (hd.view (separate_wire r (Word P) (Word P))).left (Fin r → B × Word P)
  exact (h.view (separate_wire r (Shift P) (B × Word P))).view
    (Wiring.array (I := Fin r) (inputView_wire P B))

theorem batch_phase_output (B : Type) [Reg B] [Fintype B] [DecidableEq B]
    (hd : ApproxBlock (productLayer P r) d δ) :
    ApproxBlock (copies r (outputPhase (full P) B)) d δ := by
  rw [outputPhase_eq, copies_view, copies_left, copies_adjoint, pair_array]
  have h := (hd.view (separate_wire r (Word P) (Word P))).adjoint.left (Fin r → B × Word P)
  exact (h.view (separate_wire r (Shift P) (B × Word P))).view
    (Wiring.array (I := Fin r) (outputView_wire P B))

theorem copies_cost {X : Sq A} (h : Gates 3 X g a) (r : ℕ) :
    ApproxBlock (copies r X) (max (r*g) a) 0 :=
  ApproxBlock.of_gate (Gates.array (fun _ : Fin r => X) (fun _ => h))


/-- The uniform layers and all modular additions are exact. Each phase
batch contributes at most δ, independently of r. -/
theorem coherent_batch {U : Sq (Word P × B)} (hu : Gates 3 U g a)
    (hd : ApproxBlock (productLayer P r) d δ) :
    ApproxBlock (copies r (coherent (Taylor.sandwich (full P) U)))
      (r*(g + 88*P + 2) + a + 2*d + 2) (2*δ) := by
  have hm := (mix_gates P).right (Word P × B)
  have he := hm.adjoint.mul (outputShift_gates P B)
  have hc := (hu.left (Shift P)).mul (inputShift_gates P B)
  have ho : IsIso (outputPhase (full P) B) := diagonal_iso fun _ => norm_turn _
  have hi : IsIso (inputPhase (full P) B) := diagonal_iso fun _ => norm_turn _
  have h₁ := (copies_cost he r).mul (batch_phase_output B hd) (iso_op_le (copies_iso r ho))
  have h₂ := h₁.mul (copies_cost hc r) (iso_op_le (copies_iso r hc.iso))
  have h₃ := h₂.mul (batch_phase_input B hd) (iso_op_le (copies_iso r hi))
  have h₄ := h₃.mul (copies_cost hm r) (iso_op_le (copies_iso r hm.iso))
  rw [← copies_mul, ← copies_mul, ← copies_mul, ← copies_mul] at h₄
  rw [coherent, sandwich_eq]
  simp only [Matrix.mul_assoc] at h₄ ⊢
  exact h₄.mono (by
    simp only [Nat.mul_add, Nat.mul_left_comm r 42, Nat.mul_left_comm r 2, Nat.mul_left_comm r 88]
    omega) (by linarith)

/-- Finite implementation of the shift average on r subwords. One core
circuit is used on each subword, with two batched product circuits total. -/
theorem parallel_twirl {X : Sq (Word P)} (hx : Compiles X g)
    (hd : ApproxBlock (productLayer P r) d δ) :
    ApproxBlock (overlap X ^ r • copies r (qft P))
      (r*(2*g + 90*P + 2) + g + 2*d + 2) (2*δ) := by
  obtain ⟨w,hw,U,hU,rfl⟩ := hx
  have h := hide_batch (coherent_batch hU hd)
  rw [zeros_word, width_word] at h
  exact h.mono (by nlinarith [Nat.mul_le_mul_left r hw]) le_rfl

/-- Single-subword form of the same twirl. -/
theorem single_twirl {X : Sq (Word P)} (hx : Compiles X g)
    (hd : ApproxBlock (phasePair (full P)) d δ) :
    ApproxBlock (overlap X • qft P) (3*g + 90*P + 2*d + 4) (2*δ) := by
  have single {D : Type} [Reg D] : Wiring (Equiv.funUnique (Fin 1) D) := by
    intro i
    exact ⟨(default,i), fun _ => rfl⟩
  have array_eq {D : Type} (M : Sq D) :
      copies 1 M = M.submatrix (Equiv.funUnique (Fin 1) D) (Equiv.funUnique (Fin 1) D) := by
    ext x y
    simp [copies, parallel]
  have hp := hd.view single
  rw [← array_eq, pair_array] at hp
  have hh := hp.view (separate_wire 1 (Word P) (Word P)).symm
  simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hh
  have h := (parallel_twirl hx hh).view single.symm
  convert h.mono (by omega : 1*(2*g + 90*P + 2)+g+2*d+2 ≤ 3*g+90*P+2*d+4) le_rfl using 1
  ext x y
  simp [copies, parallel]

end UnitaryQFT.Twirl
