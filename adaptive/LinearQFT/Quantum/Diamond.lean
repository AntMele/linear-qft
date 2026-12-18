import LinearQFT.Quantum.Standard
import LinearQFT.Quantum.Preservation

/-! The diamond distance as a real supremum over all finite reference systems. No factor of one half is taken. -/

noncomputable section
namespace LinearQFT.Process
open NormCheck

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def tests (F G : Process A B) : Set ℝ :=
  {u | ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (X : Sq (A × R)), traceNorm X ≤ 1 ∧
        u = traceNorm ((F.withRef R).act X - (G.withRef R).act X)}

def diamond (F G : Process A B) := sSup (tests F G)

theorem tests_nonempty (F G : Process A B) : (tests F G).Nonempty := by
  refine ⟨_,Unit,inferInstance,inferInstance,0,?_,rfl⟩
  exact (standard _ _).mp (TraceLE.zero.mono (by norm_num))

variable {F G : Process A B}

theorem tests_bounded (hf : F.TP) (hg : G.TP) : BddAbove (tests F G) := by
  refine ⟨1+1,?_⟩
  rintro _ ⟨R,f,r,X,h,rfl⟩
  have hh := (standard _ _).mpr h
  exact (standard _ _).mp (((hf.withRef R).contract hh).sub ((hg.withRef R).contract hh))

theorem diamond_le (hf : F.TP) (hg : G.TP) (ε : ℝ) :
    diamond F G ≤ ε ↔ F.DiamondLE G ε := by
  rw [diamond_iff]
  constructor
  · intro h R _ _ X hx
    exact (le_csSup (tests_bounded hf hg) ⟨R,_,_,X,hx,rfl⟩).trans h
  · intro h
    apply csSup_le (tests_nonempty F G)
    rintro _ ⟨R,f,r,X,hx,rfl⟩
    exact h R X hx

end LinearQFT.Process
