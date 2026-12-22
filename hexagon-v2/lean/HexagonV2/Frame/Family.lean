import HexagonV2.Frame.Recover

/-!
# Isolating the small correction

The hypothesis below goes from the masked, uncorrected matrix to
the corrected matrix. All circuits before and after that step, including
the amplification with an integer threshold, are charged in Lean.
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


open HexagonV2.Boost
open scoped Matrix.Norms.L2Operator

def Single :=
  ∃ C l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    Approx (qft (2^l)) (C*2^l) (C*l) (1/2^(2^l/16))

def Restores :=
  ∀ c : ℕ, ∃ d l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    let q := eighth l*8
    let t := eighth l*7
    let g := overlapCount l
    Close (base q t g) (c*2^l) (c*q) (1/2^(2^l)+1/2^(2^l)) →
    Close (restored q t g) (d*2^l) (d*q) (1/2^(2^l/4))

theorem parameters (hl : 16 ≤ l) :
    let q := eighth l*8
    let g := overlapCount l
    8 ≤ q ∧ 0 < g ∧ g+1 ≤ 2^q ∧ 2^l ≤ 3*q*g ∧ q < 2048*l := by
  intro q g
  have he : q*(g+1) = 2^l := word_divides hl
  obtain ⟨hlow,hhigh⟩ := eighth_bounds (l:=l) (by omega)
  obtain ⟨_,hg,_,_⟩ := Plug.batch_bounds hl
  have hm : g+1 ≤ 2^q := by
    have hu : l ≤ q := by unfold q; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [← he]
    exact Nat.le_mul_of_pos_left _ (by unfold q; omega)
  have hq : q ≤ q*g := Nat.le_mul_of_pos_right _ hg
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_assoc]
  exact ⟨by unfold q; omega,hg,hm,by omega,by unfold q; omega⟩

theorem error_step (hp : 128 ≤ p) :
    1/(2:ℝ)^(p/4) + 1/2^p ≤ 1/2^(2*(p/16)+6) := by
  have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*(p/16)+6+1 ≤ p/4 by omega)
  have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*(p/16)+6+1 ≤ p by omega)
  apply (add_le_add (one_div_le_one_div_of_le (by positivity) h₁)
    (one_div_le_one_div_of_le (by positivity) h₂)).trans
  rw [pow_succ]
  field_simp
  norm_num

theorem one_block (h : Restores) : Single := by
  obtain ⟨a,ha⟩ := restricted_layer
  obtain ⟨b,hb⟩ := offset_layer
  obtain ⟨H⟩ := control_exists
  obtain ⟨d,l₀,hd⟩ := h a
  refine ⟨recoverRate H d b*2048,max l₀ 16,?_⟩
  intro l hl
  obtain ⟨hm,hl'⟩ := max_le_iff.mp hl
  obtain ⟨hq,hg,hh,hr,hu⟩ := parameters hl'
  have he := word_divides hl'
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl'
  have hx := ha _ _ _ (eighth l*7) hq hg hh hr
  rw [he] at hx
  have hw := hd l hm hx
  have hy : Close (restored (eighth l*8) (eighth l*7) (overlapCount l))
      (d*(eighth l*8*(overlapCount l+1))) (d*(eighth l*8)) (1/2^(2^l/4)) := by
    rw [he]; exact hw
  have ht := (eighth_bounds (l:=l) (by omega)).1
  have hv := recover (r:=2^l/16) H hy (hb _ _ _ hq hg hh hr) hq (by omega) hh
    (scalar_ok (by omega) (count_le _)) (by omega) (error_step (by omega))
  rw [he] at hv
  exact hv.mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide)))
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hu.le) le_rfl

end HexagonV2.Frame
