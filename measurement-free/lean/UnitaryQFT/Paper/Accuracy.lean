import UnitaryQFT.Quantum.PaddedIdeal
import UnitaryQFT.Paper.WordSize
import UnitaryQFT.Paper.Statement

/-! The ideal comparison circuit works at arbitrary precision by padding.
For the gate bound the remaining construction need only supply the
finite implementation at the explicit word widths and series cutoffs. -/

noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT

variable {p n m K G : ℕ}

def lengthExponent (n m : ℕ) := Nat.clog 2 (65536+n+4*m)

theorem length_range (n m : ℕ) :
    let p := lengthExponent n m
    16 ≤ p ∧ n ≤ 2^p ∧ m ≤ (2^p:ℕ)/4 ∧ 2^p ≤ 2*(65536+n+4*m) := by
  let p := lengthExponent n m
  have hl : 65536+n+4*m ≤ 2^p := Nat.le_pow_clog (by decide) _
  have hp : 16 ≤ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by norm_num; omega : (2:ℕ)^16 ≤ 2^p)
  have he : 2^p.pred < 65536+n+4*m :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have hs : 2^p = 2^p.pred*2 := by rw [← pow_succ, show p.pred + 1 = p from Nat.succ_pred_eq_of_pos (by omega : 0 < p)]
  change 16 ≤ p ∧ n ≤ 2^p ∧ m ≤ (2^p:ℕ)/4 ∧ 2^p ≤ 2*(65536+n+4*m)
  exact ⟨hp,by omega,by omega,by omega⟩

def shrink (n P : ℕ) (h : n ≤ P) (F : Process (Word P) (Word P)) :=
  truncate n (P-n) ((Nat.add_sub_of_le h).symm ▸ F)

theorem shrink_bound {P : ℕ} (h : n ≤ P) (F : Process (Word P) (Word P)) {d : ℝ}
    (hf : F.TP) (he : Process.diamond F (fourierChannel P) ≤ d) :
    (shrink n P h F).TP ∧ Process.diamond (shrink n P h F) (fourierChannel n) ≤ d := by
  have cast_bound (t : ℕ) (e : P = n+t) :
      (truncate n t (e ▸ F)).TP ∧
        Process.diamond (truncate n t (e ▸ F)) (fourierChannel n) ≤ d := by
    subst P
    exact truncate_bound hf he
  exact cast_bound (P-n) (Nat.add_sub_of_le h).symm

def ideal (n m : ℕ) : Process (Word n) (Word n) :=
  let hr := length_range n m
  shrink n _ hr.2.1 (channel (pack_size hr.1))

/-- The ideal construction, without any gate complexity hypothesis. -/
theorem ideal_bound (n m : ℕ) :
    (ideal n m).TP ∧ Process.diamond (ideal n m) (fourierChannel n) ≤ 1 / (2:ℝ)^m := by
  have hr := length_range n m
  obtain ⟨hf,he⟩ := ideal_accuracy hr.1
  exact shrink_bound hr.2.1 _ hf (he.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hr.2.2.1)))

theorem ideal_arbitrary (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    (ideal n (precision ε)).TP ∧
    Process.diamond (ideal n (precision ε)) (fourierChannel n) ≤ ε :=
  ⟨(ideal_bound _ _).1, (ideal_bound _ _).2.trans (precision_spec he)⟩

/-- With this specific parameter choice, the only premise still required
for the gate bounds is the finite implementation of the corrected average. -/
def FiniteImplementation (K G : ℕ) : Prop :=
  ∀ p l : ℕ, 16 ≤ p → K*(l+1) ≤ 2^p →
    Realization (wordWidth p) (pairIndex p) (cutoff p) G l

theorem sufficient (h : FiniteImplementation K G) : Synthesis (K+65536) G := by
  intro p l hl
  have hp : 16 ≤ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by norm_num; nlinarith : (2:ℕ)^16 ≤ 2^p)
  exact ⟨_,_,_,pack_size hp,word_even p,(word_range p).1,
    (cutoff_spec (by omega : 0 < p)).1,h p l hp (by nlinarith)⟩

theorem finite_upper (h : FiniteImplementation K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) :=
  conditional_upper (sufficient h) (by omega)

theorem finite_exponential (h : FiniteImplementation K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1 / (2:ℝ)^n) (C*n) (C*n) :=
  conditional_exponential (sufficient h) (by omega)

end UnitaryQFT.Dyadic
