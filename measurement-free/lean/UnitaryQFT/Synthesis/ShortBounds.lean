import UnitaryQFT.Paper.Statement

/-! A circuit on sufficiently large powers of two suffices for both
resource estimates. The block size is chosen before padding. -/
noncomputable section
namespace UnitaryQFT

def CircuitBounds :=
  ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
    (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n))

theorem bounds_of_short {k g : ℕ} (h : Short k g) (hk : 0 < k) : CircuitBounds := by
  let D := 720 * gateFactor k g + 4 * workFactor k g + 1
  refine ⟨D,?_,?_⟩
  · intro n hn ε he
    obtain ⟨ha,hb⟩ := (arbitrary_accuracy h hk hn he).both
    have hp := (bit_range hn (precision ε)).1
    have hg : 360 * gateFactor k g ≤ D := by unfold D; omega
    have hw : 2 * workFactor k g * bits n (precision ε) + 1 ≤ D * bits n (precision ε) := by
      unfold D
      rw [add_mul,add_mul,one_mul]
      nlinarith
    exact ⟨ha.mono (Nat.mul_le_mul_right _ hg) hw,hb.mono (Nat.mul_le_mul_right _ hg) hw⟩
  · intro n hn
    obtain ⟨ha,hb⟩ := (exponential_accuracy h hk hn).both
    have hf := Nat.mul_le_mul_left (2 * workFactor k g) (bit_range hn n).2
    unfold D
    exact ⟨ha.mono (by nlinarith) (by nlinarith),hb.mono (by nlinarith) (by nlinarith)⟩

end UnitaryQFT
