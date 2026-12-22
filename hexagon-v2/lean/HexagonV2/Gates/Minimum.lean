import HexagonV2.Gates.Physical

/-! # The attainable gate counts, with no bound on workspace -/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {w n a C : ℕ}
  {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

/-- The auxiliary register can vary across contenders. -/
def costs (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) : Set ℕ :=
  {g | ∃ (a : ℕ) (l : List (Gate (w+a))), l.length = g ∧
       Process.diamond (output l e) (Process.single V) ≤ ε}

def minimum (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) := sInf (costs e V ε)

/-- Both sides of the asymptotic estimate, plus the additive lower bound.
The first field rules out an infimum over an empty set. -/
structure Optimal (e : Pos A ≃ Fin w) (V : Sq A) (n C : ℕ) (ε : ℝ) : Prop where
  attained : minimum e V ε ∈ costs e V ε
  data : n ≤ minimum e V ε
  additive : (n : ℝ) + Real.logb 2 (1/ε) - 5 ≤ minimum e V ε
  lower : n + precision ε ≤ 3 * minimum e V ε
  upper : minimum e V ε ≤ C * (n + precision ε)

theorem optimal_of_list (T : Precision.Tests n V) (hn : 4 ≤ n)
    (hp : 0 < ε) (he : ε < 1) {l : List (Gate (w+a))}
    (hl : l.length ≤ C * (n + precision ε))
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    Optimal e V n C ε := by
  have hm : l.length ∈ costs e V ε := ⟨a,l,rfl,hd⟩
  have hmin : minimum e V ε ∈ costs e V ε := Nat.sInf_mem ⟨_,hm⟩
  have hu : minimum e V ε ≤ C * (n + precision ε) := (Nat.sInf_le hm).trans hl
  obtain ⟨a',best,hb,hb'⟩ := hmin
  obtain ⟨hdata,hadd⟩ := list_lower e best T hp he hb'
  have hlow := T.lower hn hp he (Word a') 0 _ _ (physical_cost e best)
    (physical_diamond e best T.iso hb')
  rw [hb] at hdata hadd hlow
  exact ⟨⟨a',best,hb,hb'⟩,hdata,hadd,hlow,hu⟩

end HexagonV2
