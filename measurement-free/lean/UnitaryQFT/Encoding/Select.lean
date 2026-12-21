import UnitaryQFT.Circuit.Controlled
import UnitaryQFT.Encoding.Weights

/-! A finite coherent lookup circuit. The explicit binary tree provides
an exponential upper bound for an arbitrary table. This is separate from
the efficient structured sampler in Appendix J. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X : Type} [Reg X] [Fintype X] [DecidableEq X] {m g a : ℕ}

theorem branch_gates {U : Bool → Sq X} (h : ∀ b, Gates 3 (U b) g a) :
    Gates 3 (branches U) (80*g+2) (a+1) := by
  let V := onLeft (perm flipBit) X
  have hx : Gates 3 V 1 0 := Gates.X.left X
  have he : branches U = (ctrl (U true) * V) * (ctrl (U false) * V) := by
    have hh (A : Sq X) (c d : Bool) (x y : X) :
        (ctrl A * V) (c,x) (d,y) = ctrl A (c,x) (!d,y) := by
      unfold V
      rw [← move_perm,move_left,move_col]
      rfl
    ext ⟨c,x⟩ ⟨d,y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hh]
    cases c <;> cases d <;> simp [ctrl,branches_apply,Matrix.one_apply,ite_mul,mul_ite]
  rw [he]
  exact (((ctrl_cost (h true)).mul hx).mul ((ctrl_cost (h false)).mul hx)).mono (by omega) (by omega)

def tableCost (g : ℕ) : ℕ → ℕ
  | 0 => g
  | n+1 => 80*tableCost g n+2

abbrev Bits (m : ℕ) := Fin m → Bool

theorem bit_table {U : Bits m → Sq X} (h : ∀ b, Gates 3 (U b) g a) :
    Gates 3 (multiplex U) (tableCost g m) (a+m) := by
  induction m with
  | zero =>
    apply ((h (fun _ => false)).left (Bits 0)).congr
    ext ⟨x,b⟩ ⟨y,d⟩
    rw [onLeft_apply,multiplex,Matrix.of_apply]
    rw [show (fun _ : Fin 0 => false) = d from Subsingleton.elim _ _]
  | succ m ih =>
    let V := fun b : Bool => multiplex (fun r : Bits m => U (Fin.cons b r))
    have hv (b) : Gates 3 (V b) (tableCost g m) (a+m) := ih (fun r => h (Fin.cons b r))
    have hw := ((Wiring.refl X).prod (Wiring.cons Bool m)).trans
      (((Wiring.assoc _ _ _).symm.trans ((Wiring.comm _ _).prod (Wiring.refl _))).trans
        (Wiring.assoc _ _ _))
    apply ((branch_gates hv).view hw).congr
    ext ⟨x,b⟩ ⟨y,d⟩
    let e := (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).symm
    change branches V ((e b).1,x,(e b).2) ((e d).1,y,(e d).2) = _
    rw [branches_apply,multiplex,Matrix.of_apply]
    unfold V multiplex
    rw [Matrix.of_apply]
    have hd : Fin.cons (e d).1 (e d).2 = d := e.symm_apply_apply d
    by_cases h : (e b).1 = (e d).1
    · have he : (e b).2 = (e d).2 ↔ b = d :=
        ⟨fun h' => e.injective (Prod.ext h h'),fun h' => by rw [h']⟩
      simp only [h, if_true, hd, he]
    · have h' : b ≠ d := by intro hh; exact h (by rw [hh])
      rw [if_neg h,if_neg h']

theorem word_table {U : Word m → Sq X} (h : ∀ b, Gates 3 (U b) g a) :
    Gates 3 (multiplex U) (tableCost g m) (a+m) := by
  have hh := bit_table (U := fun x => U ((bitsEquiv m).symm x))
    (fun x => h ((bitsEquiv m).symm x))
  apply (hh.view ((Wiring.refl X).prod (word_wire m))).congr
  ext ⟨x,b⟩ ⟨y,d⟩
  simp [multiplex]

end UnitaryQFT.Encoding
