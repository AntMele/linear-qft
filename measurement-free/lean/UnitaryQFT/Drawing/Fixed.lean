import UnitaryQFT.Drawing.Factor

/-! A succession of fair choices supplies the weights of the low-degree terms. One amplification step gives the ordinary circuit for an unselected row. -/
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


noncomputable def piece (k n : ℕ) (v : ℂ) (j w : ℕ) :=
  ∑ r ∈ range w, 2^j * term k n v (j+r) / 2

theorem peel (k n : ℕ) (v : ℂ) (j w : ℕ) :
    piece k n v j (w+1) =
      ((2*v)^j * mass k n j + piece k n v (j+1) w)/2 := by
  rw [piece,piece,sum_range_succ',Nat.add_zero]
  have he : (∑ i ∈ range w, 2^j * term k n v (j+(i+1)) / 2) =
      (∑ i ∈ range w, 2^j * term k n v (j+1+i) / 2) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show j+(i+1) = j+1+i by omega]
  rw [he]
  simp only [←sum_div,←mul_sum,pow_succ,mul_pow,term]
  ring

def budget : ℕ → ℕ → ℕ
  | 0,_ => 864
  | w+1,j => 76*(6000000000*(j+1)^2+budget w (j+1))+950000

def partBlock (q : Ready p (s+t) h b d) : (w j : ℕ) →
    Block (fun z : Grid s t => piece (s+t) (z.1.val*z.2.val) (ordinary p (s+t) h b) j w)
      (budget w j*p)
  | 0,j => ((Block.none _).same (by intro;simp [piece])).bound
      (by rw [budget];have := q.large;omega)
  | w+1,j => by
    refine ((Block.midpoint (gridCodec s t).pins (degreeBlock s t j q) (partBlock q w (j+1))).same
      (fun z => (peel _ _ _ _ _).symm)).bound ?_
    have := q.large
    rw [budget];ring_nf;omega

def basic (q : Ready p (s+t) h b d) :
    Block (fun z : Grid s t => center p (s+t) h b d (z.1.val*z.2.val)/2) (budget d 0*p) :=
  (partBlock q d 0).same fun z => by simp [center,Strips.low,piece,←sum_div]

def fee (d : ℕ) := 891*budget d 0 + 129

def localPhase (q : Ready p (s+t) h b d) :
    Block (fun z : Grid s t => quick p (s+t) h b d (z.1.val*z.2.val)) (fee d*p) := by
  refine (((basic q).amp (gridCodec s t).pins).same ?_).bound ?_
  · intro z
    simp only [Inner.poly,center,ordinary,quick,Strips.boost,map_div₀,map_ofNat]
    ring
  · have := q.large; unfold fee;ring_nf;omega

end Drawing

end UnitaryQFT.Preprocessing.Wired
