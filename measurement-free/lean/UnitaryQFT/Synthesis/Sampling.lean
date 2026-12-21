import UnitaryQFT.Synthesis.Cores

/-! A uniform superposition on the index word implements a sum of
separable input and output tests. The data and both shifts are controls. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

variable {P t g h l : ℕ} {R : Angle P}

abbrev Sample (P t : ℕ) := Data P × Word t → ℂ

def input (f : Sample P t) : Selector P t :=
  fun x => diagonal (fun j => f (x,j)) * wordHadamards t

def output (f : Sample P t) : Selector P t :=
  fun x => (wordHadamards t)ᴴ * diagonal (fun j => f (x,j))

theorem input_cost {f : Sample P t} (hf : Compiles (diagonal f) g) :
    Compiles (run (input f)) (g+t) := by
  have hh := Compiles.of_gate ((wordHadamards_gates t).right (Data P))
  rw [max_eq_left (Nat.zero_le _)] at hh
  convert hf.mul hh using 1
  ext ⟨y,a⟩ ⟨x,b⟩
  rw [Matrix.diagonal_mul,onRight_apply,run,of_apply,input,Matrix.diagonal_mul]
  by_cases e : y = x <;> simp [e]

theorem output_cost {f : Sample P t} (hf : Compiles (diagonal f) g) :
    Compiles (run (output f)) (g+t) := by
  have hh := Compiles.of_gate ((wordHadamards_gates t).right (Data P))
  rw [max_eq_left (Nat.zero_le _)] at hh
  rw [Nat.add_comm]
  convert hh.adjoint.mul hf using 1
  ext ⟨y,a⟩ ⟨x,b⟩
  rw [Matrix.mul_diagonal,conjTranspose_apply,onRight_apply,run,of_apply,output,
    Matrix.mul_diagonal,conjTranspose_apply]
  by_cases e : y = x <;> simp [e, Ne.symm]

def mean (f g : Sample P t) (i : Shift P) (y x : Word P) : ℂ :=
  (∑ j, g ((y,i),j) * f ((x,i),j)) / 2^t

theorem mean_eq (f g : Sample P t) (i : Shift P) (y x : Word P) :
    kernel (input f) (output g) i y x = mean f g i y x := by
  have he (j : Word t) : wordHadamards t j 0 = sc t := by
    simpa [mul_basis,plus] using congrFun (wordHadamards_apply t) j
  have hs : star (sc t) = sc t := by simp [sc]
  rw [kernel,of_apply,Matrix.mul_apply,mean,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [input,output,Matrix.diagonal_mul,Matrix.mul_diagonal,conjTranspose_apply,he,hs]
  rw [div_eq_mul_inv,← sc_mul]
  ring

theorem from_samples {f m : Sample P t} (hf : Compiles (diagonal f) g)
    (hm : Compiles (diagonal m) g)
    (he : ∀ i y x, ‖mean f m i y x - correction R i y x‖ ≤ 1/(2:ℝ)^(P+l)) :
    Tests R (g+t) l :=
  ⟨t,by omega,_,_,input_cost hf,output_cost hm,by simpa only [mean_eq] using he⟩

end UnitaryQFT.Correction
