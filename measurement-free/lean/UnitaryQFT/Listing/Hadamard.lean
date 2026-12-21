import UnitaryQFT.Listing.Toffoli
import UnitaryQFT.Circuit.Controlled

/-! Exact controlled Hadamard, including the phase relative to the
identity when the control is zero. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}


def ch (a b : Fin n) (h : a ≠ b) :=
  powT b 6 ++ [.H b] ++ powT b 7 ++ [.CNOT a b h] ++ powT b 1 ++ [.H b] ++ powT b 2

theorem ch_size (h : a ≠ b) : (ch a b h).length = 19 := rfl

theorem quarter : χ (2 : Word 3) = Complex.I := by
  rw [show (2 : Word 3) = 1+1 by decide,χ_add,eighth_phase]
  ring_nf
  rw [Complex.I_sq,half]
  ring

theorem sixth : χ (6 : Word 3) = -Complex.I := by
  rw [show (6 : Word 3) = -2 by decide,χ_neg,quarter,Complex.conj_I]

theorem seventh : χ (7 : Word 3) = sc 1 - sc 1 * Complex.I := by
  rw [show (7 : Word 3) = -1 by decide,χ_neg,eighth_phase]
  simp [sc,sub_eq_add_neg]

set_option maxHeartbeats 650000 in
theorem ch_run (h : a ≠ b) (l : List (Gate n)) (x y : State n) :
    run (ch a b h ++ l) x y =
      if y a then run (.H b::l) x y else run l x y := by
  simp only [ch,List.append_assoc,List.cons_append,List.nil_append,power,Seed.cnot_step,
    Seed.had_step,Function.update_self,Function.update_of_ne h,Function.update_idem]
  have h3 : sc 1 ^ 3 = sc 1 / 2 := by rw [pow_succ,half]; ring
  have h4 : sc 1 ^ 4 = 1/4 := by rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,half]; norm_num
  have hc : Complex.I ^ 3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
  have hu (v : Bool) (hv : y b = v) : Function.update y b v = y := by rw [←hv,Function.update_eq_self]
  cases hy : y b <;> cases y a <;>
    simp [code,seventh,sixth,quarter,eighth_phase,
      hu _ hy] <;>
    ring_nf <;> norm_num [h3,h4,hc,half,Complex.I_sq] <;> first | left; ring | ring

end Control
end UnitaryQFT.Preprocessing.Listing
