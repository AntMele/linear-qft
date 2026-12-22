import HexagonV2.Arrange.Last

/-!
# The complete overlapping layer

The first and last permutations are exact. Only the two batches of
transforms contribute to the approximation error. A third, inverse
batch will remove the offsets after the phase correction.
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem combined {η : ℝ} (hg : 0 < g)
    (h : Approx (transform (Fin g) (q*2)) a d η)
    (k : Approx (transform (Fin g) q) a d η) :
    Approx (localLayer (2^q) g) (2*a+64*(g*q)) (2*d+63) (η+η) := by
  cases g with
  | zero => omega
  | succ g =>
    exact ((doubled h).tensor (unpaired k)).mono
      (by simp only [Nat.add_mul,one_mul]; omega) (by omega) le_rfl

theorem detailed :
    ∃ c : ℕ, ∀ q g r : ℕ, 8 ≤ q → 0 < g → g+1 ≤ 2^q → r ≤ 3*q*g →
      Approx (Overlap.circuit (2^q) g) (c*((g+1)*(q+1))) (c*(q+1)) (1/2^r+1/2^r) := by
  obtain ⟨a,ha⟩ := input_move
  obtain ⟨b,hb⟩ := output_move
  obtain ⟨c,hc⟩ := HexagonV2.Words.short_batches
  refine ⟨a+b+2*c+64,?_⟩
  intro q g r hq hg hm hr
  haveI : Nonempty (Fin g) := ⟨⟨0,hg⟩⟩
  have ht := hc (Fin g) q (q*2) r hq (by omega) (by omega)
  have hu := hc (Fin g) q q r hq (by omega) (by omega)
  rw [Fintype.card_fin] at ht hu
  have v := (combined hg (ht (by omega) hr) (hu (by omega) hr)).change (front_layout q g)
  have f := v.before (ha q g hm).builds (perm_iso (first q g))
  have w := f.after (hb q g hm).builds (perm_iso (lastMap q g))
  rw [factor]
  exact w.mono (by ring_nf; omega) (by ring_nf; omega) le_rfl

theorem overlap_layer :
    ∃ C : ℕ, ∀ q g r : ℕ, 8 ≤ q → 0 < g → g+1 ≤ 2^q → r ≤ 3*q*g →
      Approx (Overlap.circuit (2^q) g) (C*(q*(g+1))) (C*q) (1/2^r+1/2^r) := by
  obtain ⟨c,hc⟩ := detailed
  refine ⟨c*2,?_⟩
  intro q g r hq hg hm hr
  apply (hc q g r hq hg hm hr).mono _ _ le_rfl
  · rw [mul_assoc,mul_comm (g+1)]
    exact Nat.mul_le_mul_left _ (by rw [← mul_assoc]; gcongr; omega)
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

end HexagonV2.Arrange
