import UnitaryQFT.Wired.Read

/-! Compute a reversible change of coordinates, apply a circuit and undo the change. By retaining the input we can select diagonal entries even if the supplied circuit has a nondiagonal block. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] {b g h : ℕ}

def around (r c : Circuit A) := seq (seq r c) (adj r)

theorem around_size {r c : Circuit A} (hr : Size r g) (hc : Size c h) :
    Size (around r c) (8*g+h) :=
  (((hr.seq hc).seq hr.adj)).mono (by omega)

def select (e : Pos B ≃ Fin b) (w : Circuit (A × B)) (c : Circuit B) : Circuit A :=
  hide e (around w (right c A))

theorem select_size {w : Circuit (A × B)} {c : Circuit B} (hw : Size w g)
    (hc : Size c h) (e : Pos B ≃ Fin b) : Size (select e w c) (8*g+h+b) :=
  (around_size hw (hc.right A)).hide e

def pullList (e : Pos B ≃ Fin b) (r : Read A B) (c : Circuit B) : Circuit A :=
  select e (copy e r) c

theorem pullList_size {c : Circuit B} (hc : Size c g) (e : Pos B ≃ Fin b) (r : Read A B) :
    Size (pullList e r c) (g+49*b) :=
  (select_size (copy_size e r) hc e).mono (by omega)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem around_has {r c : Circuit A} {f : A → A} {U : Sq A}
    (hr : Has r (move f)) (hc : Has c U) : Has (around r c) (U.submatrix f f) := by
  convert (hr.seq hc).seq hr.adj using 1
  ext i j
  simp [Matrix.mul_apply,move,ite_mul,mul_ite]

omit [Fintype B] [DecidableEq B] in
theorem around_diag {r c : Circuit A} {f : A → A} {u : A → ℂ}
    (hr : Has r (move f)) (hc : Has c (diagonal u)) (hf : Function.Injective f) :
    Has (around r c) (diagonal (fun x => u (f x))) := by
  convert around_has hr hc using 1
  ext i j
  simp [diagonal_apply,hf.eq_iff]

theorem select_has {w : Circuit (A × B)} {F : A × B → A × B} {f : A → B}
    {c : Circuit B} {U : Sq B} (hw : Has w (move F)) (hc : Has c U)
    (e : Pos B ≃ Fin b) (hf : ∀ i, F (i,zeros B) = (i,f i)) :
    Has (select e w c) (diagonal fun i => U (f i) (f i)) := by
  convert (around_has hw (hc.right A)).hide e using 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq,submatrix_apply,hf,onRight_apply,if_true]
  · simp only [diagonal_apply_ne _ hij,submatrix_apply,hf,onRight_apply,if_neg hij]

theorem pullList_has {c : Circuit B} {U : Sq B} {r : Read A B} {f : A → B}
    (hc : Has c U) (e : Pos B ≃ Fin b) (hr : Reads r f) :
    Has (pullList e r c) (diagonal fun i => U (f i) (f i)) :=
  select_has (hr.copy e) hc e (fun _ => Prod.ext rfl (xorSubset_zero _))

theorem pullList_diag {c : Circuit B} {u : B → ℂ} {r : Read A B} {f : A → B}
    (hc : Has c (diagonal u)) (e : Pos B ≃ Fin b) (hr : Reads r f) :
    Has (pullList e r c) (diagonal fun i => u (f i)) := by
  simpa only [diagonal_apply_eq] using pullList_has hc e hr

end UnitaryQFT.Preprocessing.Wired
