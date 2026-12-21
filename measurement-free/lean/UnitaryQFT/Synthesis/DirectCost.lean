import UnitaryQFT.Synthesis.FiniteWidth
import UnitaryQFT.Product.Schoolbook

/-! Unconditional finite-gate estimates. The direct implementations
of multiplication and the binary decoder give weaker costs than
Theorem I.1. The error guarantees and gate alphabet are unchanged. -/
noncomputable section
namespace UnitaryQFT.FiniteWidth
open LinearQFT

theorem phases (N : ℕ) : LocalPhaseBound N (15000000*N) := by
  intro s hs hN
  obtain ⟨w,hw,U,hU,he⟩ := Product.schoolbook hs
  have hc := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 15000000 hN)
  exact ⟨w,hw.trans hc,U,hU.mono hc hc,he⟩

theorem direct : Resources id := by
  obtain ⟨K,hK⟩ := enough
  apply sufficient (D:=15000000*(20*K)+20*K+1) hK
  intro b hb
  refine ⟨_,phases _,?_⟩
  have := scans_le (20*K*b)
  change _ ≤ (15000000*(20*K)+20*K+1)*b
  rw [add_mul,add_mul,one_mul,Nat.mul_assoc 15000000]
  omega

/-- Both error norms hold for every positive width and target error,
with one constant independent of the width and accuracy. -/
theorem finite_upper :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      let b := precision ε + Nat.clog 2 (2*n)
      Both n ε (C*b*(n+precision ε)) (C*b*b) := by
  obtain ⟨C,h⟩ := direct
  exact ⟨C,fun n hn ε hε => h n (precision ε) hn ε (precision_spec hε)⟩

theorem finite_exponential :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (C*n^2) (C*n^2) := by
  obtain ⟨C,h⟩ := direct
  refine ⟨4*C,?_⟩
  intro n hn
  obtain ⟨ha,hb⟩ := h n n hn _ le_rfl
  have hs := (bit_range hn n).2
  have eq : C*(n+n)*(n+n) = 4*C*n^2 := by ring
  have hg := (Nat.mul_le_mul_right (n+n) (Nat.mul_le_mul_left C hs)).trans_eq eq
  have hw := (Nat.mul_le_mul (Nat.mul_le_mul_left C hs) hs).trans_eq eq
  exact ⟨ha.mono hg hw,hb.mono hg hw⟩

end UnitaryQFT.FiniteWidth
