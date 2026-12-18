import LinearQFT.Compiler.Bank
import LinearQFT.Circuit.Adder

/-! Reproduce a phase while applying it to data. A single majority step suffices. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Refill

def before (a : Bool × Cell) : Bool × Cell :=
  let v := Adder.maj ((a.1,!a.2.1),a.2.2)
  (v.1.1,v.1.2,v.2)

def finish (a : Bool × Cell) : Bool × Cell :=
  let v := Adder.uma ((a.1,a.2.1),a.2.2)
  (v.1.1,!v.1.2,v.2)

theorem before_gates : Reversible 3 before 22 0 :=
  ((Reversible.x.left Bool).right Bool).seq
    ((Adder.maj_cost le_rfl).view (Wiring.assoc _ _ _).symm)

theorem finish_gates : Reversible 3 finish 22 0 :=
  ((Adder.uma_cost le_rfl).view (Wiring.assoc _ _ _).symm).seq
    ((Reversible.x.left Bool).right Bool)

def circuit (c : ℂ) := move finish * onLeft (phase (c^2)) Cell * move before

theorem cost {c : ℂ} (h : Sim S (Process.single (phase (c^2))) 0 1) :
    Weighted S (Process.single (circuit c)) 396 (fun _ => 1) := by
  have hh : Sim S (Process.single (onLeft (phase (c^2)) Cell)) 0 1 := h.left Cell
  rw [circuit,Matrix.mul_assoc]
  exact (((Sim.fixed (Runtime.coherent (of_gates before_gates.gate))).single_mul hh).single_mul
    (Sim.fixed (Runtime.coherent (of_gates finish_gates.gate)))).weighted

theorem entry (c : ℂ) (b : Bool × Cell) (x z y : Bool) :
    circuit c b (x,z,y) =
      if b = (x,(z ^^ x) ^^ y,y) then amp (c^2) (carryBit x (!z) y) else 0 := by
  have he : onLeft (phase (c^2)) Cell =
      diagonal (fun a : Bool × Cell => amp (c^2) a.1) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : j = l <;> simp [onLeft_apply,h,phase,diagonal_apply]
  have hr : finish (before (x,z,y)) = (x,(z ^^ x) ^^ y,y) := by
    cases x <;> cases z <;> cases y <;> decide
  rw [circuit,move_col,he,mul_diagonal]
  simp only [move,of_apply,hr,ite_mul,one_mul,zero_mul]
  rfl

theorem refill (c : ℂ) :
    circuit c * appendKet Bool (cell c false) =
      (1:ℂ) • (appendKet Bool (cell c true) * phase c) := by
  rw [one_smul]
  ext ⟨x,z,y⟩ b
  rw [apply_append,append_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,entry,cell,pairKet,cat,amp,phase,diagonal_apply]
  cases x <;> cases z <;> cases y <;> cases b <;>
    norm_num [carryBit] <;> ring

end Refill

end LinearQFT.Compiler
