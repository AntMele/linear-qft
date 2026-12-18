import LinearQFT.Compiler.Scanner

/-! Any adaptive program reduces to the individual dyadic rotations, with a bound on every history. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

variable {P s : ℕ}

def toScanner {V : Sq B} (R : Readout P V g) : Scanner P g (Pos B) where
  time := R.time
  unitary t := R.gate (Reg.enc.symm t)
  cost _ _ := R.cost _ _
  causal t s i h := by
    apply R.causal
    intro j hj
    simpa only [atBit,Equiv.apply_symm_apply] using h j hj

theorem Rotations.read (h : Rotations S P k) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    {V : Sq B} (R : Readout P V g) :
    Sim S (measureRight A V) (9*((g+1)*width B)) (k*((g+1)*width B)) := by
  have hw : Wiring R.ordered := by
    rintro ⟨i,u⟩
    exact ⟨R.wire i,fun _ => rfl⟩
  have hh := ((toScanner R).simulate h A).view (Wiring.refl A) ((Wiring.refl A).prod hw)
  rw [← mul_assoc,← mul_assoc]
  refine (hh.rename (H := measureRight A V) (Reg.enc (A := B)) ?_).mono le_rfl
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  intro (t : B)
  ext a ⟨c,x⟩
  rw [measure_entry,R.row]
  change _ = if a = c then ∏ i, R.gate ((Reg.enc (A := B)).symm (Reg.enc t)) i
    (atBit t i) (atBit x (R.wire i)) else 0
  rw [Equiv.symm_apply_apply]

theorem Rotations.program (h : Rotations S P k) (hf : Program P F g s r) :
    Sim S F (9*g+3*r) (k*g) := by
  induction hf with
  | coherent hU => exact (h.gates hU).mono (by omega) le_rfl
  | reset A B => exact (Sim.fixed (Runtime.reset A B)).mono (by omega) (Nat.zero_le _)
  | read A R => exact (h.read A R).mono (by omega) le_rfl
  | bind _ _ ih ih' =>
    rw [mul_add,mul_add,mul_add,add_add_add_comm]
    exact .bind ih ih'
  | coins _ ih =>
    rw [mul_add,← add_assoc,add_comm (9*_),add_assoc]
    exact .mix ih
  | left _ _ ih => exact ih.left _
  | view _ ho hi ih => exact ih.view ho hi
  | rename _ e hk ih => exact ih.rename e hk
  | mono _ hg _ hr ih =>
    exact ih.mono (Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hr))
      (Nat.mul_le_mul_left _ hg)

end LinearQFT.Compiler
