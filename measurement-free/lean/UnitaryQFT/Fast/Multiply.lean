import UnitaryQFT.Fast.Stage

/-! Recursive multiplication with a quasilinear bit count.
The exponent a specifies a width of 2^a bits, with one endpoint
included so that the residues are valid inputs to recursive calls. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Exact

def multiply (a : ℕ) : Multiplier :=
  if _h : a ≤ 16 then fun x y => ⟨x*y,Fee.mul (2^a+1)⟩
  else stage (a/2+1) (multiply (a/2+3))
termination_by a
decreasing_by omega

theorem multiply_valid (a : ℕ) : Valid (multiply a) (2^a) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [multiply]
    split
    · exact fun _ _ _ _ => rfl
    · apply stage_valid
      · rw [show 4*2^(a/2+1) = 2^(a/2+3) by
          rw [show a/2+3=a/2+1+2 by omega,pow_add _ _ 2]; ring]
        exact ih _ (by omega)
      · rw [←pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem decay (ha : 16 < a) :
    64 * (a/2+3+1)^16 ≤ (a+1)^16 := by
  have he := Nat.pow_le_pow_left (by omega : 4*(a/2+3+1) ≤ 3*(a+1)) 16
  rw [mul_pow,mul_pow] at he
  omega

theorem recursion (A a : ℕ) (ha : 16 < a) :
    2 * (2^(a/2+1+1)*(A*2^(a/2+3)*(a/2+3+1)^16)) ≤ A*2^a*(a+1)^16 := by
  have h₀ : 2^(a/2+1+1)*2^(a/2+3) ≤ 2^a*32 := by
    rw [←pow_add,show 32=2^5 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2 * A * (2^(a/2+1+1)*2^(a/2+3)) * (a/2+3+1)^16 := by ring
    _ ≤ 2 * A * (2^a*32) * (a/2+3+1)^16 := by gcongr
    _ = A * 2^a * (64 * (a/2+3+1)^16) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (decay ha)

theorem overhead {C : ℕ} (hc : ∀ k, scan k ≤ C*(k+1)) (a : ℕ) :
    2 * (2^(a/2+1+1) * ((8*(a/2+1)+16)*scan (4*2^(a/2+1)))) ≤
      1920*C*2^a*(a+1)^16 := by
  let n := a/2+1
  have hw : 4*2^n+1 ≤ 5*2^n := by
    have : 0 < 2^n := by positivity
    omega
  have hf := (hc (4*2^n)).trans (Nat.mul_le_mul_left _ hw)
  have he : 2^(n+1)*2^n ≤ 8*2^a := by
    rw [←pow_add,show 8=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have hp : a+1 ≤ (a+1)^16 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a+1) (by decide : 1 ≤ 16)
  calc
    _ ≤ 2*(2^(n+1)*(24*(a+1)*(C*(5*2^n)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hf))
    _ = 240*C*(2^(n+1)*2^n)*(a+1) := by ring
    _ ≤ 240*C*(8*2^a)*(a+1)^16 := Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hp
    _ = _ := by ring

theorem multiply_budget :
    ∃ A : ℕ, ∀ a : ℕ, Budget (multiply a) (A * 2^a * (a+1)^16) := by
  obtain ⟨C,hC⟩ := scan_bound
  let A := 1920*C + Fee.mul (2^16+1)
  refine ⟨A,?_⟩
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [multiply]
    split
    · rename_i h
      intro x y
      change Fee.mul _ ≤ A*2^a*(a+1)^16
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have hf : Fee.mul (2^a+1) ≤ Fee.mul (2^16+1) := by
        unfold Fee.mul Fee.plus
        gcongr
      exact hf.trans ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_right A
        (by positivity : 0 < 2^a)).trans (Nat.le_mul_of_pos_right _ (by positivity))))
    · rename_i h
      intro x y
      have ht := stage_budget (ih (a/2+3) (by omega)) (a/2+1) x y
      refine ht.trans ?_
      rw [mul_add _ (A*_ * _)]
      have hr := recursion A a (by omega)
      have hs := (overhead hC a).trans (Nat.mul_le_mul_right ((a+1)^16)
        (Nat.mul_le_mul_right (2^a) (show 1920*C ≤ A by unfold A; omega)))
      omega

end UnitaryQFT.Preprocessing.Fast
