import HexagonV2.Words.Finish
import HexagonV2.Words.Group

/-!
# Two stages of amplification

The only promise on the word reader is an average success probability
of at least one half. In particular we need no accuracy promise on
every label, nor a bound of order 1/K on the individual failure rate.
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

variable {U : Sq (Single s × B)}

abbrev Scratch (s : ℕ) (B : Type) := Single s × Single s × Single s × B

theorem single_limit (hq : 0 < q) : Limits q q :=
  ⟨hq,hq,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem start_zero (s : ℕ) (B : Type) [Reg B] :
    eraseStart Unit s (zeros B) = zeros (Scratch s B) := by
  simp only [eraseStart,Scratch,Single,zeros_prod,PassCost.words_zero]

omit [Fintype B] [DecidableEq B] in
theorem scratch_width (hs : s ≤ 2*q) (hw : width B ≤ c*q) :
    width (Scratch s B) ≤ (c+6)*q := by
  simp only [Scratch,width_prod,single_width,add_mul]; omega

def readingRate (H : Control) (c k l : ℕ) := boostRate H (c+6) (eraseRate k l)

theorem each_word (H : Control) (hu : Builds U (k*q) (k*q)) (hi : IsIso U)
    (hs : s ≤ 2*q) (hq : 0 < q) (hw : width B ≤ c*q) (hp : p+1 ≤ c*q)
    (phase : Batch I q (productPhase Unit s) l η) :
    Batch I q (reading U (zeros B) p) (readingRate H c k l) (6*η) := by
  have he := erasure hu hi hs hq phase
  rw [reading,start_zero]
  exact (he.per_word H (single_limit hq) (scratch_width hs hw)
    (p:=p) (by rw [add_mul]; omega) _).mono le_rfl (by ring_nf; linarith)

def listRate (H : Control) (c k l : ℕ) :=
  embedRate H (2*c+6) (readingRate H c k l)

theorem whole_list (H : Control) (hu : Builds U (k*q) (k*q)) (hi : IsIso U)
    (hs : s ≤ 2*q) (hq : 0 < q) (hw : width B ≤ c*q) (hp : p+1 ≤ c*q)
    (hp' : 3 ≤ p) (hk : Fintype.card I ≤ 2^(p-1))
    (hn : Limits (Fintype.card I*q) q) (hr : 2*r+7 ≤ c*(Fintype.card I*q))
    (hz : avg (hit U (zeros B)) ∈ Set.Icc (1/2:ℝ) 1)
    (phase : Batch I q (productPhase Unit s) l η) (he : 6*η ≤ 1/2^(2*r+6)) :
    Approx (transform I s) (listRate H c k l*(Fintype.card I*q)) (listRate H c k l*q) (1/2^r) := by
  have h := group_cost (each_word H hu hi hs hq hw hp phase)
  have hc := reading_block hi (zeros B) hz p
  rw [start_zero,← zeros_word (p+1),← zeros_prod] at hc
  apply finish_block H hn h transform_iso _ _ (gamma_power hp' hz hk)
  · rw [group_block hc,sub_self,norm_zero,add_zero]
    exact he
  · rw [width_array,mul_left_comm,width_prod,width_word]
    apply Nat.mul_le_mul_left
    change width (Scratch s B) + (p+1) ≤ _
    have := scratch_width hs hw
    rw [add_mul,mul_assoc 2]; rw [add_mul] at this; omega
  · exact hr.trans (Nat.mul_le_mul_right _ (by omega))

end HexagonV2.Words
