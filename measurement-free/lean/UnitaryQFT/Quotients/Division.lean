import UnitaryQFT.Circle.Average

/-! Each row of the reciprocal table needs a short division. Starting from 1, each step doubles the quotient and the remainder and appends the next quotient bit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Exact.Run

def step (d : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  if d ≤ 2*u.2 then (2*u.1+1, 2*u.2-d) else (2*u.1,2*u.2)

def divide (b d : ℕ) : ℕ → Charged (ℕ × ℕ)
  | 0 => ⟨if d ≤ 1 then (1,0) else (0,1),Fast.scan b⟩
  | i+1 =>
    let z := divide b d i
    ⟨step d z.out,z.cost+Fast.scan b⟩

theorem digits_spec (hd : 0 < d) (b i : ℕ) :
    d * (divide b d i).out.1 + (divide b d i).out.2 = 2^i ∧
    (divide b d i).out.2 < d := by
  induction i with
  | zero =>
    simp only [divide,pow_zero]
    split <;> simp <;> omega
  | succ i ih =>
    simp only [divide,step,pow_succ]
    split
    · simp only [mul_add,mul_one]
      rw [Nat.mul_left_comm d 2]
      omega
    · simp only
      rw [Nat.mul_left_comm d 2]
      omega

theorem quotient_le (hd : 0 < d) (b i : ℕ) : (divide b d i).out.1 ≤ 2^i := by
  have hh := (digits_spec hd b i).1
  have := Nat.le_mul_of_pos_left (divide b d i).out.1 hd
  omega

theorem divide_cost (b d i : ℕ) : (divide b d i).cost = (i+1)*Fast.scan b := by
  induction i with
  | zero => simp [divide]
  | succ i ih => simp only [divide,ih,add_mul,one_mul]

def row (p j : ℕ) := divide (5*p) (j+1) (5*p)
def bill (p K : ℕ) := ∑ j : Fin K, ((row p j.val).cost + Fast.scan (5*p))

theorem bill_bound : ∃ C : ℕ, ∀ {p K}, Sampling.Budget p K → bill p K ≤ C*2^p*(p+1) := by
  obtain ⟨A,hA⟩ := Fast.scan_bound
  refine ⟨7*2*A*5,fun {p K} h => ?_⟩
  calc
    _ = K*(5*p+2)*Fast.scan (5*p) := by simp [bill,row,divide_cost]; ring
    _ ≤ 7*(2*2^p)*(A*(5*(p+1))) := by
      have hk := h.upper
      have he := Nat.mul_le_mul_left K h.positive
      have hc := hA (5*p)
      apply Nat.mul_le_mul
      · ring_nf at he hk ⊢
        omega
      · exact hc.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end Quotients

end UnitaryQFT.Preprocessing.Wired
