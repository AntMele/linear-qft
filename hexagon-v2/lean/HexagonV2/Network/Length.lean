import HexagonV2.Network.Recursion

/-!
# From the recursive lengths to arbitrary lists

Round the number of input words up to a power of four and multiply
by the size of the fixed seed. Padding is just one more sparse layer.
The same structural bounds apply to the transpose.
-/

noncomputable section
namespace HexagonV2.Network
open LinearQFT LinearQFT.Expanders Matrix Finset UnitaryQFT.Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {c d e f n m B C : ℕ}

theorem power_four (n : ℕ) (hn : 0 < n) :
    n ≤ 4^Nat.clog 4 n ∧ 4^Nat.clog 4 n ≤ 4*n ∧ Nat.clog 4 n ≤ Nat.clog 2 n := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,?_⟩
  · by_cases h : 1 < n
    · have hp := Nat.clog_pos (by decide : 1 < 4) h
      have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
      rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]
      omega
    · rw [show n=1 by omega, Nat.clog_one_right]; decide
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
      ((Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_left (by decide) _))

theorem length_bounds (K : Seed) (n : ℕ) (hn : 0 < n) :
    let p := Nat.clog 4 n
    n ≤ count p K.r ∧ count p K.r ≤ (4 * count 0 K.r)*n := by
  intro p
  have he : count p K.r = 4^p * count 0 K.r := by
    simp only [count,zero_mul,pow_zero,one_mul,mul_comm p 2,pow_mul]
    rfl
  have hp : 0 < count 0 K.r := by rw [count_power]; positivity
  obtain ⟨h₁,h₂,_⟩ := power_four n hn
  rw [he,mul_right_comm 4 (count 0 K.r)]
  exact ⟨h₁.trans (Nat.le_mul_of_pos_right _ hp),Nat.mul_le_mul_right _ h₂⟩

structure Certificate (A : Matrix J I ℤ) (C : ℕ) : Prop where
  additions : Both A (C*Fintype.card I)
  program : ∃ B ≤ C, Program B A (C*Fintype.card I) (7*Nat.clog 2 (Fintype.card I)+2)

theorem Certificate.mono {A : Matrix J I ℤ} (h : Certificate A B) (hbc : B ≤ C) :
    Certificate A C := by
  obtain ⟨b,hb,hp⟩ := h.program
  exact ⟨h.additions.mono (Nat.mul_le_mul_right _ hbc),b,hb.trans hbc,
    hp.mono (Nat.mul_le_mul_right _ hbc) le_rfl⟩

theorem Certificate.both {A : Matrix J I ℤ} (h : Certificate A C) :
    let k := C*Fintype.card I
    let d := 7*Nat.clog 2 (Fintype.card I)+2
    ∃ B ≤ C, Program B A k d ∧ Program B Aᵀ k d := by
  obtain ⟨b,hb,hp⟩ := h.program
  exact ⟨b,hb,hp,hp.transpose⟩

end HexagonV2.Network
