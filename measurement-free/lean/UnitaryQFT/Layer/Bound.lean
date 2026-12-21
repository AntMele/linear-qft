import UnitaryQFT.Correction.Generate
import UnitaryQFT.Synthesis.ScalarTwirl

/-! Operator error for a concrete list with zero-initialized work wires. Each composition uses disjoint work registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

def Close (c : Circuit A) (X : Sq A) (d : ℝ) : Prop :=
  ∃ V, Has c V ∧ ‖V - X‖ ≤ d

omit [Reg B] [Reg D] [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D] in
theorem contract (h : Has c X) : ‖X‖ ≤ 1 := by
  let f := config (Assembly.pos A) c.aux
  have hf : ‖move f‖ ≤ 1 := iso_op_le (initial_holds (Assembly.pos A) c.aux).move_iso
  have he : X = (move f)ᴴ * (run (Wired.compile c (Assembly.pos A)) * move f) := by
    rw [←h.compile (Assembly.pos A)]
    ext i j
    simp [Matrix.mul_apply,move,ite_mul,mul_ite,f]
  rw [he]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_one₀ hf (norm_nonneg _) ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_one₀ (iso_op_le (run_iso _)) (norm_nonneg _) hf))

theorem exact (h : Has c X) : Close c X 0 := ⟨_,h,by simp⟩

theorem Close.seq (hc : Close c X d) (ht : Close t Y e) (hX : ‖X‖ ≤ 1) :
    Close (Wired.seq c t) (Y*X) (d+e) := by
  obtain ⟨M,hm,h₁⟩ := hc
  obtain ⟨N,hn,h₂⟩ := ht
  refine ⟨_,hm.seq hn,?_⟩
  rw [show N*M-Y*X = N*(M-X)+(N-Y)*X by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (contract hn)).trans h₁))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hX).trans h₂)))

theorem Close.adj (hc : Close c X d) : Close (Wired.adj c) Xᴴ d := by
  obtain ⟨_,hx,he⟩ := hc
  exact ⟨_,hx.adj,by rw [←conjTranspose_sub,l2_opNorm_conjTranspose];exact he⟩

theorem Close.mono (hc : Close c X d) (h : d ≤ e) : Close c X e := by
  obtain ⟨_,hx,he⟩ := hc
  exact ⟨_,hx,he.trans h⟩

theorem of_diagonal {v : A → ℂ} (h : Inner.Approx c v d) : Close c (diagonal v) d := by
  obtain ⟨f,hf,he⟩ := h
  have hn := (norm_nonneg _).trans (he (zeros A))
  exact ⟨_,hf,(operator_error_iff _ _ hn).mp (diagonal_near hn he)⟩

end Layer

end UnitaryQFT.Preprocessing.Wired
