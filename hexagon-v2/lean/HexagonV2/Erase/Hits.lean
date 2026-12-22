import HexagonV2.Erase.Clear

/-!
# Probability of a correct read

On a correct estimate, undoing the reader takes the squared norm of
the corresponding slice of its output. Incorrect estimates have a
nonzero old input and cannot contribute to this matrix element.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open LinearQFT.Circuit
variable [Reg A]

def success (g : B → A) (v : A → Ket B) (x : A) :=
  ∑ i, if g i = x then ‖v x i‖^2 else 0

theorem erasure_entry {F : Sq A} (hF : IsIso F) (R : Sq (A × B)) (g : B → A)
    (b : B) (v : A → Ket B)
    (h : ∀ a i x, (R * (init A b * F)) (a,i) x = F a x * v x i) (x z : A) :
    ∑ u, clear R (fun p => g p.2) ((z,b),zeros A) ((u,b),x) * F u x =
      F z x * ↑(success g v x) := by
  let M := (init (A × B) (zeros A))ᴴ * clear R (fun p => g p.2) * init (A × B) x
  let P := (init A b)ᴴ * M * init A b
  let D := fun y => ((∑ i, if g i=x then ‖v y i‖^2 else 0 : ℝ) : ℂ)
  have he : Fᴴ * P * F = diagonal D := by
    have hh := filter_diagonal hF _ v h (fun i => decide (g i=x))
    unfold P M
    rw [erase_filter,block_change,Matrix.mul_assoc]
    simpa only [D,decide_eq_true_eq] using hh
  have hc : P * F = F * diagonal D := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hF.gram,
      Matrix.one_mul]
  have hk := congrArg (fun Q : Sq A => Q z x) hc
  dsimp only at hk
  rw [Matrix.mul_apply,Matrix.mul_diagonal] at hk
  simp only [P,M,slice_entry] at hk
  exact hk

def hit (U : Sq (ListWord I s × B)) (b : B) (x : ListWord I s) :=
  ∑ c, ‖answers U b (x,c) x‖^2

theorem hit_eq (U : Sq (ListWord I s × B)) (b : B) (x : ListWord I s) :
    success Prod.fst (fun x i => answers U b i x) x = hit U b x := by
  rw [success,Fintype.sum_prod_type,sum_comm]
  simp [hit]

theorem erased (U : Sq (ListWord I s × B)) (b : B) (x z : ListWord I s) :
    ∑ u, clear (reader U) (fun p => p.2.1) ((z,0,b),0) ((u,0,b),x) * transform I s u x =
      transform I s z x * ↑(hit U b x) := by
  rw [← hit_eq]
  have hz : zeros (ListWord I s) = 0 := by
    change zeros (I → Word s) = _
    rw [zeros_array,zeros_word]
    rfl
  simpa only [hz] using erasure_entry transform_iso (reader U) Prod.fst (0,b) _
    (fun a i y => reads U b a y i) x z

end HexagonV2.Erase
