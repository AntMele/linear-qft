import LinearQFT.Compiler.Normalize

/-! A heralded ancillary state, with every reset and measurement charged. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Runtime

theorem pre {U : Op A B} (h : Runtime (Process.single U) (fun _ => g))
    (hg : Runtime G (fun _ => k)) :
    Runtime (Program.before U G) (fun _ => g+k) :=
  (h.seq hg).rename (((Equiv.uniqueProd G.Outcome Unit).symm).trans
    (Equiv.sigmaEquivProd _ _).symm) (fun _ => rfl)

theorem single_mul {U : Op A B} {V : Op B C} (h : Runtime (Process.single U) (fun _ => g))
    (hv : Runtime (Process.single V) (fun _ => k)) :
    Runtime (Process.single (V * U)) (fun _ => g+k) := h.pre hv

theorem layout {e : A ≃ B} (he : Wiring e) :
    Runtime (Process.single (perm e)) (fun _ => 0) := by
  have hm : (1 : Sq B).submatrix (Equiv.refl B) e = perm e := by
    ext i j; simp [perm, Matrix.one_apply]
  rw [← hm]
  exact (coherent Discrete.skip).view (Wiring.refl B) he

theorem append {v : Ket B} (hv : Ready 3 v g k) :
    Runtime (Process.single (appendKet A v)) (fun _ => width B+9*g) := by
  obtain ⟨U,hu,hx⟩ := hv
  have he : onRight A U * zeroIn A B = appendKet A v := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, zeroIn, append_product, right_product, hx, append_product]
  rw [← he]
  exact (reset _ _).single_mul (coherent (of_gates (hu.right A)))

end Runtime

def piece (v : Ket (B × C)) (i : C) : Ket B := fun x => v (x,i)

def attempt (A : Type) [DecidableEq A] (v : Ket (B × C)) : Process A (A × B) :=
  ⟨C,fun i => appendKet A (piece v i)⟩

theorem attempt_cost {v : Ket (B × C)} (hv : Ready 3 v g k) :
    Runtime (attempt A v) (fun _ => width (B × C)+9*g+width C) := by
  have h := ((Runtime.append (A := A) hv).view (Wiring.assoc A B C)
    (Wiring.refl A))
  change Runtime (Process.single ((appendKet A v).submatrix
    (Equiv.prodAssoc A B C) (Equiv.refl A))) _ at h
  apply (h.pre (Runtime.read (A × B) C)).rename (Equiv.refl C)
  intro i
  ext ⟨a,b⟩ a'
  change appendKet A (piece v i) (a,b) a' =
    ((readRight (A × B) C).K i * (appendKet A v).submatrix
      (Equiv.prodAssoc A B C) (Equiv.refl A)) (a,b) a'
  rw [readRight_mul]
  rfl

end LinearQFT.Compiler
