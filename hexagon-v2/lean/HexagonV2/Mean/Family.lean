import HexagonV2.Mean.Error

/-!
# From two diagonal tests to the corrected physical layer

Only the two tests and their common random bits have to be supplied.
The conversion includes state preparation, erasure, the use of the
approximate layer and the error on its accepted entries.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Frame HexagonV2.Arrange

def Tests (q t g a b : ℕ) (η : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Reg B)
    (P Q : Data q g × B → ℂ), LinearQFT.Circuit.width B ≤ a ∧
    Builds (diagonal P) a b ∧ Builds (diagonal Q) a b ∧ accurate q t g P Q η

def Samples :=
  ∃ c l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    Tests (eighth l*8) (eighth l*7) (overlapCount l)
      (c*2^l) (c*l) (1/2^(3*2^l))

theorem error (hn : 4 ≤ n) :
    1/(2:ℝ)^n + 1/2^n + 1/2^n ≤ 1/2^(n/4) := by
  rw [← add_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ha := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2+n/4 ≤ n by omega)
  rw [pow_add] at ha
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)+1+1 ≤ 2^2)
    (by positivity)) ha

theorem restore (hs : q*(g+1) = n) (hn : 4 ≤ n)
    (hp : Tests q t g a b (1/2^(3*n)))
    (hu : Close (base q t g) c d (1/2^n+1/2^n)) :
    Close (restored q t g) (c+75*a) (d+2*b+72) (1/2^(n/4)) := by
  obtain ⟨B,hf,he,hr,P,Q,hw,hp,hq,ha⟩ := hp
  obtain ⟨_,V,hv,hv'⟩ := single_call hu hp hq
  refine ⟨restored_norm _ _ _,V,hv.mono (by omega) (by omega),?_⟩
  rw [← dist_eq_norm]
  apply (dist_triangle _ (terms (base q t g) P Q) _).trans
  rw [dist_eq_norm,dist_eq_norm]
  exact (add_le_add hv' (operator_error hs ha)).trans (error hn)

theorem restoration (h : Samples) : Restores := by
  obtain ⟨b,l₀,hb⟩ := h
  intro c
  refine ⟨c+75*b+72,max l₀ 16,?_⟩
  intro l hl q t g hu
  obtain ⟨hm,hk⟩ := max_le_iff.mp hl
  have hp : 4 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ l)
  have he := restore (word_divides hk) hp (hb _ hm) hu
  have hq : l ≤ q := by
    have := (eighth_bounds (l:=l) (by omega)).1
    unfold q; omega
  have hz := Nat.mul_le_mul_left b hq
  apply he.mono _ _ le_rfl
  · rw [add_mul,add_mul,mul_assoc]; omega
  · change c*q+2*(b*l)+72 ≤ _
    rw [add_mul,add_mul,mul_assoc 75]; omega

end HexagonV2.Mean
