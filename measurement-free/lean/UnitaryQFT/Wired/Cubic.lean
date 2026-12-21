import UnitaryQFT.Wired.Adjoint

/-! A physical three-call circuit implements the noncommutative cubic on the zero block. Its reflections include all work wires of the supplied list. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Amplifier
variable {A : Type} [Reg A] {n a g : ℕ} {c : Circuit A} {U : Sq A}

theorem triple_block (gs : List (Gate (n+a))) :
    block n (a+(a+1)) (regroup n a (a+1) (triple n a gs)) = cubic (block n a gs) := by
  let f := pad (a+1) ∘ both n a
  have hi : Function.Injective f := by
    intro x y he
    apply (both n a).injective
    funext j
    exact ((pad_on _ _).read _ j).symm.trans ((congrFun he _).trans ((pad_on _ _).read _ j))
  have he : cubic (block n a gs) =
      zeroBlock (init (Word n) (0 : Word a))
        (amplify (init (Word n) (0 : Word a)) (unit n a gs)) :=
    (amplify_cubic (init_iso _) (unit_iso gs)).symm
  ext i j
  rw [he,block_entry,reindexed,read_block]
  have hu := exact_entry (triple_spec n a gs) hi (i,0) (j,0)
  simpa only [f,Function.comp_apply,both_zero] using hu

def amplifyList (e : Pos A ≃ Fin n) (c : Circuit A) : Circuit A :=
  literal e (regroup n c.aux (c.aux+1) (triple n c.aux (Wired.compile c e)))

theorem Size.amplifyList (h : Size c g) (e : Pos A ≃ Fin n) :
    Size (Wired.amplifyList e c) (891*g+129) := by
  apply (literal_size _ _).mono
  simp only [regroup,List.length_map]
  have := triple_size n c.aux (Wired.compile c e)
  have := h.compile e
  have := h.space
  omega

theorem cubic_coords {B D : Type} [Fintype B] [Fintype D] (e : B ≃ D) (X : Sq D) :
    (cubic X).submatrix e e = cubic (X.submatrix e e) := by
  rw [cubic,cubic,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

theorem Has.amplifyList [Fintype A] (h : Has c U) (e : Pos A ≃ Fin n) :
    Has (Wired.amplifyList e c) (cubic U) := by
  have hh := literal_has e (regroup n c.aux (c.aux+1) (triple n c.aux (Wired.compile c e)))
  refine Eq.mp (congrArg (Has (Wired.amplifyList e c)) ?_) hh
  rw [←h.recover e,←cubic_coords,←triple_block]
  ext i j
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,block_entry,encode,encode]

end UnitaryQFT.Preprocessing.Wired
