import UnitaryQFT.Drawing.Points

/-! The local degree is fixed before the circuit is generated. A degree-j term needs j copies of one short dyadic multiplier and j ordered samples. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g s t j h : ℕ}


open Calibration

variable (q : Ready p k h b d)
include q

def baseBlock (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => base p k h b) (5000000000*p) :=
  (dyadic A (prepare (k+h) p).out.main (fractional p k h b)
    ((base_small q).trans (by norm_num))).bound (by have := (lengths q).1; have := q.large;omega)

def twiceBlock (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => 2 * ordinary p k h b) (5000000000*p) := by
  let z := (prepare (k+h) p).out.main
  let w := fractional p k h b+(b-1)
  have he : z.val w = 2*ordinary p k h b := by
    unfold w ordinary base
    simp only [Gaussian.val,pow_add]
    conv_rhs => rw [show (2:ℂ)^b = 2^(b-1)*2 by
      rw [←pow_succ,Nat.sub_add_cancel q.short]]
    dsimp [z]
    field_simp
  have hh : ‖z.val w‖ ≤ 1/4 := by
    rw [he,norm_mul,Complex.norm_ofNat]
    have hv : ‖ordinary p k h b‖ ≤ 1/16 := short_bound q
    linarith
  exact ((dyadic A z w hh).same (fun _ => he)).bound (by
    unfold w;have := (lengths q).1;have := q.large;have := q.width;omega)

def raised (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    (j : ℕ) → Block (fun _ : A => (2 * ordinary p k h b)^j) (5000000000*p*j+864)
  | 0 => ((Block.one A).same (by intro;simp)).bound (by omega)
  | j+1 => (((raised A j).prod (twiceBlock q A)).same
    (by intro;rw [pow_succ])).bound (by ring_nf;omega)

omit q in
def degreeBlock (s t j : ℕ) (q : Ready p (s+t) h b d) :
    Block (fun z : Grid s t => (2*ordinary p (s+t) h b)^j *
      mass (s+t) (z.1.val*z.2.val) j) (6000000000*p*(j+1)^2) := by
  refine ((raised q (Grid s t) j).prod (binomial s t j)).bound ?_
  have h₀ : s+t+1 ≤ 2*p := by have := q.large; have := q.grid;omega
  have hh := Nat.mul_le_mul_left ((j+1)^2) h₀
  have := q.large
  ring_nf at hh ⊢
  omega

end Drawing

end UnitaryQFT.Preprocessing.Wired
