import HexagonV2.Words.Normalize

/-!
# Batches of short transforms with two amplifications

The list size may grow up to 2^q. We take 200q+3 bits in the first
normalization. A second normalization for the whole list achieves the
requested precision. The word reader here uses the verified serial
routine only at constant accuracy.
-/

noncomputable section
namespace HexagonV2.Words
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Simulation HexagonV2.Twice HexagonV2.Checks
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype W] [DecidableEq W] [Reg W]
  {I : Type} [Fintype I] [DecidableEq I] {F G : Sq A}
  {q k K l u g s p a b d : ℕ} {η ε : ℝ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Erase HexagonV2.Arithmetic

open HexagonV2.Boost HexagonV2.Correction HexagonV2.PerWord
variable {c r : ℕ} {z : ℝ}

theorem readers :
    ∃ c : ℕ, ∀ q s : ℕ, 0 < s → s ≤ 2*q →
      ∃ (a : ℕ) (U : Sq (Single s × (Unit → Word a))), IsIso U ∧
        width (Unit → Word a) ≤ c*q ∧ Builds U (c*q) (c*q) ∧
        avg (hit U (zeros (Unit → Word a))) ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨c,hc⟩ := word_tests
  refine ⟨c*4,?_⟩
  intro q s hs hu
  obtain ⟨a,gs,ha,hg,_,hd⟩ := hc s 2 hs
  have he : c*(s+2) ≤ c*4*q := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have hv := PassCost.copies Unit (prepare_word s (hg.trans he))
  simp only [Fintype.card_unit,one_mul] at hv
  refine ⟨a,_,copies_iso (wordUnit_iso gs),?_,hv,?_⟩
  · rw [width_array,Fintype.card_unit,one_mul,width_word]; exact ha.trans he
  · rw [zeros_array,zeros_word]
    exact average_hit_mem (wordUnit_iso gs) hd (enough_precision (by simp))

theorem words_error (r : ℕ) : 6*(1/(2:ℝ)^(2*r+9)) ≤ 1/2^(2*r+6) := by
  rw [show 2*r+9 = (2*r+6)+3 by omega,pow_add _ _ 3]
  field_simp
  norm_num

theorem short_batches :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r : ℕ), 8 ≤ q → 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q →
      r ≤ 3*q*Fintype.card I →
      Approx (transform I s) (C*(Fintype.card I*q)) (C*q) (1/2^r) := by
  obtain ⟨H⟩ := control_exists
  obtain ⟨c,hc⟩ := readers
  obtain ⟨l,hl⟩ := product
  refine ⟨listRate H (c+204) c l,?_⟩
  intro I _ _ _ q s r hq hs hw hn hr
  obtain ⟨a,U,hi,hu,hb,hz⟩ := hc q s hs hw
  have hk : 0 < Fintype.card I := Fintype.card_pos
  have hm : q ≤ Fintype.card I*q := Nat.le_mul_of_pos_left _ hk
  have hn' := Limits.batch hk (by omega : 0 < q) hn
  have hr' : r ≤ 3*(Fintype.card I*q) := by simpa only [mul_assoc,mul_comm q] using hr
  have hp := hl I q s (2*r+9) hs hw hn (by rw [mul_assoc,mul_comm q]; omega)
  have hv : width (Unit → Word a) ≤ (c+204)*q := hu.trans
    (Nat.mul_le_mul_right _ (by omega))
  exact whole_list H hb hi hw (by omega) hv (p:=200*q+3)
    (by rw [add_mul]; omega) (by omega)
    (hn.trans (Nat.pow_le_pow_right (by decide) (by omega))) hn'
    (by rw [add_mul]; omega) hz hp (words_error r)

end HexagonV2.Words
