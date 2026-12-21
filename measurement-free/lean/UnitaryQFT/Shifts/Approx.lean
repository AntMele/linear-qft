import UnitaryQFT.Shifts.Entries

/-!
Assembly with approximate zero blocks. We keep the shifts available for
input and output tests. The cost and error of the core are charged once,
and those of the product layer twice.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {B : Type} [Reg B] [Fintype B] [DecidableEq B]
  {P q r g d : ℕ} {δ ε : ℝ} {Φ : Angle P}

/-- Multiplication when the left factor has a contractive target. -/
private theorem multiply {X Y : Sq B} (hx : ApproxBlock X g δ) (hy : ApproxBlock Y d ε)
    (hu : IsIso X) : ApproxBlock (X * Y) (g+d) (δ+ε) := by
  have h := (hy.adjoint.mul hx.adjoint (iso_op_le (adj_iso hu))).adjoint
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    Nat.add_comm, add_comm ε] at h

theorem sandwich_approx {U : Sq (Word P × B)}
    (hu : ApproxBlock U g δ) (hφ : ApproxBlock (phasePair Φ) d ε) :
    ApproxBlock (multiplex (Taylor.sandwich Φ U)) (g + 2*d + 84*P + 2) (δ + 2*ε) := by
  have hi : ApproxBlock (inputPhase Φ B) d ε := by
    rw [inputPhase_eq]
    exact (hφ.left _).view (inputView_wire _ _)
  have ho : ApproxBlock (outputPhase Φ B) d ε := by
    rw [outputPhase_eq]
    exact (hφ.adjoint.left _).view (outputView_wire _ _)
  have si := inputShift_gates P B
  have so := outputShift_gates P B
  have hs := (hu.left (Shift P)).mul (ApproxBlock.of_gate si) (iso_op_le si.iso)
  have he := (multiply ho hs (diagonal_iso fun _ => norm_turn _)).mul hi
    (iso_op_le (diagonal_iso fun _ => norm_turn _))
  rw [sandwich_eq]
  exact (multiply (ApproxBlock.of_gate so) he so.iso).mono (by omega) (by linarith)

theorem sandwich_products {U : Sq (Word (q*r) × B)} (even : q/2 + q/2 = q)
    (hu : ApproxBlock U g δ) (hφ : ApproxBlock (products q r) d ε) :
    ApproxBlock (multiplex (Taylor.sandwich (near q r) U))
      (g + 2*d + 108*(q*r) + 2) (δ + 2*ε) :=
  (sandwich_approx hu (phasePair_approx_one even hφ)).mono (by omega) le_rfl

/-- Preparing the uniform shifts, unpreparing them and hiding their wires
adds 4P gates and 2P work qubits, with no error. -/
theorem average_approx {U : Shift P → Sq B} (hu : ApproxBlock (multiplex U) g δ) :
    ApproxBlock (∑ i, (↑(‖uniformShifts P i‖ ^ 2) : ℂ) • U i) (g + 6*P) δ := by
  have hm := (mix_gates P).right B
  have hh := ApproxBlock.of_gate hm
  have h := (multiply hh.adjoint (hu.mul hh (iso_op_le hm.iso)) (adj_iso hm.iso)).hide
  have he := coherent_sum (1 : Sq B) U
  rw [Matrix.mul_one] at he
  simp only [show ∀ V : Sq B, zeroBlock 1 V = V from fun V => by simp [zeroBlock]] at he
  rw [coherent] at he
  rw [zeros_prod, zeros_word, width_prod, width_word, ← Matrix.mul_assoc,
    he] at h
  exact h.mono (by omega) (by linarith)

private def pad (P : ℕ) : Word P × Shift P ≃ Space P Unit where
  toFun z := ((z.1,()),z.2)
  invFun z := (z.1.1,z.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pad_wire (P : ℕ) : Wiring (pad P) := by
  rintro ((i|i)|i)
  · exact ⟨Sum.inl i, fun _ => rfl⟩
  · exact nomatch i
  · exact ⟨Sum.inr i, fun _ => rfl⟩

private theorem pad_block (Φ : Angle P) (U : Sq (Word P)) :
    (multiplex (Taylor.sandwich Φ (onLeft U Unit))).submatrix (pad P) (pad P) =
      multiplex (Taylor.localPart Φ U) := by
  ext ⟨y,j⟩ ⟨x,i⟩
  change (if j = i then Taylor.sandwich Φ (onLeft U Unit) i (y,()) (x,()) else 0) =
    (if j = i then Taylor.localPart Φ U i y x else 0)
  split
  · rw [Taylor.sandwich, Taylor.localPart, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, submatrix_apply]
    change _ * onLeft U Unit (y-i.2,()) (x+i.1,()) * _ = _
    rw [onLeft_apply, if_pos rfl]
    rfl
  · rfl

/-- Only the data and the two shifts remain exposed. The block of the core
may be any matrix, including the comparison block with its scalar factor. -/
theorem localPart_approx {U : Sq (Word P)}
    (hu : ApproxBlock U g δ) (hφ : ApproxBlock (phasePair Φ) d ε) :
    ApproxBlock (multiplex (Taylor.localPart Φ U)) (g + 2*d + 84*P + 2) (δ + 2*ε) := by
  rw [← pad_block]
  exact (sandwich_approx (hu.left Unit) hφ).view (pad_wire _)

/-- The retained part of the actual word construction, with no Taylor
correction applied yet. One product layer is used before and one after U. -/
theorem local_products {U : Sq (Word (q*r))} (even : q/2 + q/2 = q)
    (hu : ApproxBlock U g δ) (hφ : ApproxBlock (products q r) d ε) :
    ApproxBlock (multiplex (Taylor.localPart (near q r) U))
      (g + 2*d + 108*(q*r) + 2) (δ + 2*ε) := by
  rw [← pad_block]
  exact (sandwich_products even (hu.left Unit) hφ).view (pad_wire _)

end UnitaryQFT.Shifts
