import LinearQFT.Compiler.Inject

/-! Pay for the recursive call with the change in the number of unfilled slots. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Phases
variable {I : Type} [Fintype I] [DecidableEq I] (C : Phases I) (s : I → Bool)
  (i : I) (t : ℕ)

theorem refill (e : s i = false)
    (ih : Sim (C.omitAt i).pack (Process.single (phase (C.z i ^ 2))) 0 1) :
    Trial C.pack (phase (C.z i)) s (t+1) := by
  refine (C.access s i true).spend (Refill.cost ih) (by decide)
    (fun _ => 1) ?_ ?_ ?_
  · intro j
    rw [e]
    exact Refill.refill _
  · simp [Process.single]
  · change (1:ℝ) * (∑ _ : Unit, ‖(1:ℂ)‖^2 * (4^1 *
      (C.omitAt i).pack.value (rest i s) t)) ≤ _
    simp only [Bank.value,Fintype.sum_unique,norm_one,one_pow,pow_one,one_mul]
    rw [C.count s i,e]
    simp only [Bool.false_eq_true,↓reduceIte,add_comm 1]
    exact le_of_eq (congrArg (4 * ·) (credit_fill _ _))

theorem inject (e : s i = true)
    (ih : Sim (C.omitAt i).pack (Process.single (phase (C.z i ^ 2))) 0 1) :
    Trial C.pack (phase (C.z i)) s (t+1) := by
  refine (C.access s i false).spend (Injection.cost ih) (by decide)
    (Injection.factor (C.z i)) ?_ ?_ ?_
  · intro j
    rw [e]
    exact Injection.correct _ _
  · change ∑ j : (Σ _ : Bool, Unit), ‖sc 1 * amp (C.z i) j.1‖^2 = (1:ℝ)
    norm_num [Fintype.sum_sigma,Fintype.sum_bool,amp,norm_mul,C.unit,norm_sc_sq]
  · let E := (C.omitAt i).pack.empty (rest i s)
    change (5/4:ℝ) * (∑ j : (Σ _ : Bool, Unit), ‖sc 1 * amp (C.z i) j.1‖^2 *
      ((4:ℝ)^(Injection.price j.1)*credit E t)) ≤ 4 * credit (C.pack.empty s) (t+1)
    rw [C.count s i,e,if_pos rfl,zero_add]
    norm_num [Fintype.sum_sigma,Fintype.sum_bool,amp,norm_mul,C.unit,norm_sc_sq,
      Injection.price]
    have he : credit (E+1) t = 5/4 * credit E t := by
      rw [credit,credit,pow_succ]; ring
    have hh := credit_take E t
    rw [he] at hh
    change _ ≤ 4 * credit E (t+1)
    linarith

theorem step (ih : Sim (C.omitAt i).pack (Process.single (phase (C.z i ^ 2))) 0 1) :
    Sim C.pack (Process.single (phase (C.z i))) 0 1 := by
  intro x t
  cases t with
  | zero => exact stop _ _ _
  | succ t =>
    cases e : (show I → Bool from x) i with
    | false => exact C.refill x i t e ih
    | true => exact C.inject x i t e ih

end Phases

end LinearQFT.Compiler
