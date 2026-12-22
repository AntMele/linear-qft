import HexagonV2.Mean.Terms

/-!
# Entrywise correction on the accepted region

The coefficient only needs to be accurate where both masks pass.
We use extra scalar precision to pay for the dimension factor. The
circuit error of the Fourier layer itself incurs no such factor.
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


open HexagonV2.Frame

theorem restored_norm (q t g : ℕ) : ‖restored q t g‖ ≤ 1 := by
  have hh : ‖filterOut (2^q) g (2^t)‖ ≤ 1 := Taylor.mask_norm (fun _ => by split <;> simp)
  have hi : ‖cutoff (2^q) g (2^t)‖ ≤ 1 := Taylor.mask_norm (fun _ => by split <;> simp)
  rw [restored,norm_smul,projected]
  apply mul_le_one₀ (by norm_num) (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
    (mul_le_one₀ hh (norm_nonneg _) (iso_op_le target_iso))) (norm_nonneg _) hi)

theorem scalar_entry {x y : Data q g} (t : ℕ) :
    restored q t g y x =
      base q t g y x * (7/8 * turn (Overlap.residual x y)) := by
  simp only [restored,Matrix.smul_apply,smul_eq_mul,projected,base,cutoff,filterOut,
    Matrix.mul_diagonal,diagonal_mul,← corrected_entry]
  ring

def accurate (q t g : ℕ) (P Q : Data q g × B → ℂ) (δ : ℝ) : Prop :=
  ∀ (x y : Data q g), allowed (2^t) x.2 → valid (2^t) y.2 →
    ‖avg (fun z => P (x,z) * Q (y,z)) - 7/8 * turn (Overlap.residual x y)‖ ≤ δ

omit [Reg B] [DecidableEq B] in
theorem entry_error {P Q : Data q g × B → ℂ} (h : accurate q t g P Q η)
    (hd : 0 ≤ η) (y x : Data q g) :
    ‖(terms (base q t g) P Q - restored q t g) y x‖ ≤ η := by
  rw [Matrix.sub_apply,scalar_entry,terms,of_apply,← mul_sub]
  by_cases ha : allowed (2^t) x.2
  · by_cases hb : valid (2^t) y.2
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((entry_le_op _ y x).trans (base_norm _ _ _))).trans (h x y ha hb)
    · simpa [base,filterOut,diagonal_mul,Matrix.mul_diagonal,cutoff,hb] using hd
  · simpa [base,cutoff,Matrix.mul_diagonal,ha] using hd

theorem dimension (q g : ℕ) :
    Fintype.card (Data q g) ≤ 2^(2*(q*(g+1))) := by
  simp only [Data,Source,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    ← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  ring_nf; omega

omit [DecidableEq B] [Reg B] in
theorem operator_error {P Q : Data q g × B → ℂ} (hs : q*(g+1) = n)
    (h : accurate q t g P Q (1/2^(3*n))) :
    ‖terms (base q t g) P Q - restored q t g‖ ≤ 1/(2:ℝ)^n := by
  refine (op_le_entries (by positivity) (entry_error h (by positivity))).trans ?_
  have hcard := dimension q g
  rw [hs] at hcard
  have hk : (Fintype.card (Data q g) : ℝ) ≤ 2^(2*n) := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,
    one_mul,← pow_add,show 2*n+n=3*n by omega]

end HexagonV2.Mean
