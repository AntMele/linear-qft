import UnitaryQFT.Shifts.Approx
import UnitaryQFT.Synthesis.WordCost

/-! The two halves of the residual correction act on opposite sides of
one unconditional call. Here a selector is a circuit on t bits controlled
by a data word and the two shifts. The indices of its internal tests need
not be encoded in any particular way. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

variable {P t g h a : ℕ} {d : ℝ}
abbrev Data (P : ℕ) := Word P × Shift P
abbrev Selector (P t : ℕ) := Data P → Sq (Word t)

def run (f : Selector P t) : Sq (Data P × Word t) :=
  Matrix.of fun y x => if y.1 = x.1 then f x.1 y.2 x.2 else 0

def kernel (pre post : Selector P t) (i : Shift P) : Sq (Word P) :=
  Matrix.of fun y x => (post (y,i) * pre (x,i)) 0 0

def act (pre post : Selector P t) (F : Shift P → Sq (Word P)) (i : Shift P) :=
  Taylor.applyEntries (kernel pre post i) (F i)

private theorem run_mul (post : Selector P t) (F : Sq (Data P)) (y x : Data P)
    (v : Word t) : (run post * onLeft F (Word t)) (y,0) (x,v) =
      post y 0 v * F y x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [run, of_apply, onLeft_apply, ite_mul, zero_mul, Fintype.sum_ite_eq,
    mul_ite, mul_zero, Fintype.sum_ite_eq']

private theorem run_entry (pre post : Selector P t) (F : Sq (Data P)) (y x : Data P) :
    (run post * onLeft F (Word t) * run pre) (y,0) (x,0) =
      (post y * pre x) 0 0 * F y x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,sum_comm]
  simp only [run_mul]
  simp only [run, of_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem sandwich (pre post : Selector P t) (F : Shift P → Sq (Word P)) :
    zeroBlock (init (Data P) (0 : Word t))
      (run post * onLeft (multiplex F) (Word t) * run pre) =
      multiplex (act pre post F) := by
  ext ⟨y,j⟩ ⟨x,i⟩
  rw [read_block, run_entry]
  by_cases e : j = i <;> simp [multiplex,act,Taylor.applyEntries,kernel,e]

/-- Decompose the multiplier into its columns. -/
theorem entry_bound {M F : Sq (Word P)} (hm : ∀ y x, ‖M y x‖ ≤ d)
    (hf : ‖F‖ ≤ 1) : ‖Taylor.applyEntries M F‖ ≤ (2:ℝ)^P * d := by
  let col (x : Word P) := diagonal (fun y => M y x) * F *
    diagonal (fun z => if z = x then (1:ℂ) else 0)
  have he : Taylor.applyEntries M F = ∑ x, col x := by
    ext y x
    simp [Taylor.applyEntries,col,Matrix.sum_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_ite]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => d) ?_).trans ?_)
  · intro x _
    have hd := (norm_nonneg _).trans (hm x x)
    have h₁ : ‖diagonal (fun y => M y x)‖ ≤ d := by
      have hh := diagonal_near (f:=fun y => M y x) (g:=fun _ => 0) hd
        (fun i => by simpa using hm i x)
      simpa using (operator_error_iff _ _ hd).mp hh
    have h₂ : ‖diagonal (fun z => if z = x then (1:ℂ) else 0)‖ ≤ 1 :=
      Taylor.mask_norm (by intro i; split <;> simp)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hf).trans h₁)))
  · simp

def correction (R : Angle P) (i : Shift P) : Sq (Word P) :=
  Matrix.of fun y x => (7/8:ℂ) * turn (R (x+i.1) (y-i.2) + R x i.2 - R i.1 (y-i.2))

theorem correction_eq (R Φ : Angle P) (A : Sq (Word P)) (i : Shift P) :
    Taylor.applyEntries (correction R i) (Taylor.localPart Φ A i) =
      correctedTerm Φ R A i := by
  ext y x
  simp only [Taylor.applyEntries, correction, Matrix.of_apply, Taylor.localPart,
    Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, correctedTerm, correctedPhase]
  change _ * (turn (-Φ i.1 (y-i.2)) * A (y-i.2) (x+i.1) * turn (Φ x i.2)) = _
  rw [turn_add (Φ x i.2 - _), sub_eq_add_neg (Φ x i.2), turn_add (Φ x i.2)]
  ring

end UnitaryQFT.Correction
