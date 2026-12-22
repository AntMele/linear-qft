import HexagonV2.Plug.Last

/-!
# Sharing the same approximate call between all terms

We first factor the ideal selection into controlled input tests, one
unconditional call and controlled output tests. The approximation
error therefore enters once, independently of the number of terms.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}

open UnitaryQFT.Taylor
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

omit [DecidableEq A] in
theorem mux_mul (U V : I → Sq A) :
    multiplex U * multiplex V = multiplex (fun i => U i * V i) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j <;> simp [Matrix.mul_apply,multiplex,Fintype.sum_prod_type,
    mul_ite,ite_mul,h]

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem mux_const (U : Sq A) : multiplex (fun _ : I => U) = onLeft U I := by
  ext ⟨x,i⟩ ⟨y,j⟩; rw [onLeft_apply]; rfl

def markIn (p : I → A → Bool) : Option I → Sq ((A × B) × Flags)
  | none => perm (toggle (fun _ => (true,false)))
  | some i => perm (toggle (fun x => (!(p i x),false)))

def markOut (t : I → A → Bool) (c : I → ℂ) : Option I → Sq ((A × B) × Flags)
  | none => perm (toggle (fun _ => (false,true)))
  | some i => unitPart (c i) • perm (toggle (fun x => (false,!(t i x))))

theorem markIn_iso (p : I → A → Bool) : IsIso (multiplex (markIn (B:=B) p)) := by
  apply multiplex_iso; rintro (_|i) <;> exact perm_iso _

theorem markOut_iso (t : I → A → Bool) (c : I → ℂ) :
    IsIso (multiplex (markOut (B:=B) t c)) := by
  apply multiplex_iso; rintro (_|i)
  · exact perm_iso _
  · intro x
    rw [markOut,smul_mulVec,len_smul,unitPart_norm,one_mul,perm_iso]

theorem factor (U : Sq (A × B)) (p t : I → A → Bool) (c : I → ℂ) :
    multiplex (weightedTerm U p t c) = multiplex (markOut t c) *
      (onLeft (onLeft U Flags) (Option I) * multiplex (markIn p)) := by
  rw [← mux_const,mux_mul,mux_mul]
  congr 1; funext i
  cases i with
  | none => exact Matrix.mul_assoc _ _ _
  | some i => rw [weightedTerm,flagCircuit,markOut,markIn,Matrix.smul_mul,Matrix.mul_assoc]

def select (D : Device (A × B)) (p t : I → A → Bool) (c : I → ℂ) :=
  (((D.left Flags).left (Option I)).before (multiplex (markIn p))).after
    (multiplex (markOut t c))

theorem select_correct {D : Device (A × B)} {U : Sq (A × B)}
    (h : D.implements U η) (p t : I → A → Bool) (c : I → ℂ) :
    (select D p t c).implements (multiplex (weightedTerm U p t c)) η := by
  rw [factor]
  exact (((h.left _).left _).before (markIn_iso _)).after (markOut_iso _ _)

end HexagonV2.Plug
