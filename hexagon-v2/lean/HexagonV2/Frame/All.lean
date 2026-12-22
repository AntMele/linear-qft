import HexagonV2.Frame.Padding

/-!
# All input sizes and error tolerances from a single block
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem overhead (hl : 1 ≤ n) (l₀ c : ℕ) :
    let l := l₀+4+Nat.clog 2 n
    16*n ≤ 2^l ∧ c*2^l+416*2^l ≤ (c+416)*2^(l₀+5)*n ∧
      c*l+252 ≤ (c*(l₀+5)+252)*(Nat.clog 2 n+1) := by
  intro l
  obtain ⟨hl,hu⟩ := round_up n hl
  have he : 2^l = 2^(l₀+4)*2^Nat.clog 2 n := pow_add _ _ _
  refine ⟨?_,?_,?_⟩
  · rw [he]; exact Nat.mul_le_mul (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show 4 ≤ l₀+4 by omega)) hl
  · rw [← add_mul,he,show l₀+5=l₀+4+1 by omega,pow_succ _ (l₀+4),mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
  · unfold l; ring_nf; omega

def Parallel :=
  ∃ c : ℕ, ∀ n m : ℕ, 0 < n →
    Approx (qft n) (c*(n+m)) (c*(Nat.clog 2 (n+m)+1)) (1/2^(m+1))

theorem all_widths (h : Single) : Parallel := by
  obtain ⟨c,l₀,hc⟩ := h
  refine ⟨(c+416)*2^(l₀+5)+(c*(l₀+5)+252),?_⟩
  intro n m hn
  obtain ⟨hp,hg,hd⟩ := overhead (show 1 ≤ n+m by omega) l₀ c
  have he := hc (l₀+4+Nat.clog 2 (n+m)) (by omega)
  apply (pad he (s:=n) (by omega)).mono
  · exact hg.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem plain_lists (h : Parallel) :
    ∃ c : ℕ, ∀ n m : ℕ, 0 < n → ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      ∃ (a : ℕ) (l : List (Gate (n+a))), a ≤ c*(n+m) ∧
        l.length ≤ c*(n+m) ∧ Scheduled l (c*(Nat.clog 2 (n+m)+1)) ∧
        Meets l (plainWires n) (qft n) ε := by
  obtain ⟨c,hc⟩ := h
  refine ⟨2*c,?_⟩
  intro n m hn ε hε
  have he : 2*(1/(2:ℝ)^(m+1)) ≤ ε := by
    rw [pow_succ]
    apply le_trans _ hε
    field_simp
    exact le_rfl
  obtain ⟨a,l,ha,hg,hd,hm⟩ := (hc n m hn).printed (plainWires n) he
  rw [mul_assoc,mul_assoc]
  refine ⟨a,l,ha,hg,?_,hm⟩
  obtain ⟨layers,h₁,h₂,h₃⟩ := hd
  exact ⟨layers,h₁,h₂,by omega⟩

end HexagonV2.Frame
