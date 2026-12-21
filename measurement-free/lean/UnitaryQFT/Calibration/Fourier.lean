import UnitaryQFT.Calibration.Products
import UnitaryQFT.Classical.Discard
import UnitaryQFT.Synthesis.ScalarCalibrate

/-! The other simulation, in Appendix E, uses the entire initialized
block of the seed QFT. The entry in row y and column x is stored at
(x,y) so we can use the same coefficient collector as in Appendix D. -/
namespace UnitaryQFT.Preprocessing.Calibration.Fourier
open LinearQFT LinearQFT.Circuit Exact Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {s n w a d g C p : ℕ}

def input (w a : ℕ) (x : Word s) (i : Fin (s+w+a)) : Bool :=
  Sum.elim (fun j => Sum.elim (fun k : Fin s => x.val.testBit k.val) (fun _ => false)
    (finSumFinEquiv.symm j)) (fun _ => false) (finSumFinEquiv.symm i)

def order (s w : ℕ) : Pos (Word s × Word w) ≃ Fin (s+w) := finSumFinEquiv

theorem input_eq (w a : ℕ) (x : Word s) :
    input w a x = config (order s w) a (x,0) := by
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := (order s w).surjective i
    simp only [input,config,order,Equiv.symm_apply_apply,Sum.elim_inl]
    change Fin s ⊕ Fin w at j
    erw [Equiv.symm_apply_apply]
    cases j with
    | inl k => rfl
    | inr k => exact (bit_zero k.val).symm
  | inr i => simp [input,config]

def table (gs : List (Gate (s+w+a))) : Run.Charged (Data s) :=
  Run.store fun x y =>
    let z := Seed.simulate gs (input w a y) (input w a x)
    ⟨z.num,z.cost⟩

noncomputable def core (gs : List (Gate (s+w+a))) : Sq (Word s) :=
  Matrix.of fun y x => run gs (input w a y) (input w a x)

theorem table_count (gs : List (Gate (s+w+a))) :
    (table gs).cost = Seed.tabulationCost s gs := by
  rw [table,Run.store_cost _ (fun x y => Seed.cost gs (input w a y) (input w a x))]
  rw [Seed.tabulationCost,sq]

theorem table_entry (gs : List (Gate (s+w+a))) (x y : Word s) :
    value (table gs).out gs.length x y = core gs y x := by
  simp only [table,Run.store_out]
  exact Seed.correct gs _ _

theorem stable (gs : List (Gate (s+w+a))) :
    Stable (table gs).out gs.length := by
  rw [table,Run.store_out]
  exact fun _ _ => Seed.disk _ _ _

theorem listed {U : Sq (Word s × Word w)} (hu : Alphabet U g a) :
    ∃ gs : List (Gate (s+w+a)), gs.length ≤ g ∧
      core gs = zeroBlock (init (Word s) (0 : Word w)) U := by
  obtain ⟨gs,hg,he⟩ := gate_list_with (order s w) hu
  refine ⟨gs,hg,?_⟩
  ext y x
  let z : Word s × Word w := (x,0)
  let t : Word s × Word w := (y,0)
  have h := congrArg (fun M => M (config (order s w) a t) z) he
  have hi := (initial_holds (order s w) a).injective
  change (run gs * move (config (order s w) a)) (config (order s w) a t) z =
    (move (config (order s w) a) * U) (config (order s w) a t) z at h
  rw [move_col, Matrix.mul_apply] at h
  rw [core,of_apply,input_eq,input_eq,read_block]
  simpa only [move,Matrix.of_apply,hi.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using h

theorem layout (s w a : ℕ) :
    Wiring (splitWires (order s w) a).symm := by
  rintro ⟨j,_⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    refine ⟨Sum.inl ((order s w).symm i),?_⟩
    intro x
    change (splitWires (order s w) a).symm x (finSumFinEquiv (.inl i)) = _
    simp only [splitWires,Equiv.symm_apply_apply,Equiv.coe_fn_symm_mk,Sum.elim_inl]
    rfl
  | inr i =>
    refine ⟨Sum.inr i,?_⟩
    intro x
    change (splitWires (order s w) a).symm x (finSumFinEquiv (.inr i)) = _
    simp only [splitWires,Equiv.symm_apply_apply,Equiv.coe_fn_symm_mk,Sum.elim_inr]
    rfl

theorem compiled (gs : List (Gate (s+w+a))) :
    Compiles (core gs) (gs.length+a+w) := by
  have ht := ((Compiles.of_gate (run_alphabet gs).gates_three).view (layout s w a)).hide.hide
  simp only [width_word,zeros_word,max_eq_left (Nat.zero_le _)] at ht
  convert ht using 1
  ext y x
  rw [core,of_apply,input_eq,input_eq,read_block,read_block,submatrix_apply]
  have h (z : Word s × Word w) : (splitWires (order s w) a).symm (z,0) =
      config (order s w) a z := by
    funext j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i => simp [splitWires,config]
    | inr i =>
      simp only [splitWires,config,Equiv.symm_apply_apply,Equiv.coe_fn_symm_mk,Sum.elim_inr]
      exact bit_zero i
  rw [h,h]

end UnitaryQFT.Preprocessing.Calibration.Fourier
