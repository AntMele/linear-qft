import HexagonV2.Words.Reader

/-!
# Grouping equal ports across a batch

The diagonal for a list of products is the tensor product of its
one-word diagonals. The change of layout requires no gates.
-/

noncomputable section
namespace HexagonV2.Words
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Simulation HexagonV2.Twice HexagonV2.Checks
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype W] [DecidableEq W] [Reg W]
  {I : Type} [Fintype I] [DecidableEq I] {F G : Sq A}
  {q k K l u g s p a b d : ℕ} {η ε : ℝ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Erase HexagonV2.Arithmetic

def flatten (I A : Type) : (I → Unit → A) ≃ (I → A) where
  toFun x i := x i ()
  invFun x i _ := x i
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatten_layout (I A : Type) [Fintype I] [DecidableEq I] [Reg A] :
    Wiring (flatten I A) := by
  rintro ⟨i,k⟩
  exact ⟨(i,(),k),fun _ => rfl⟩

def ports (I : Type) (s : ℕ) : (I → Twice.Pair Unit s) ≃ Twice.Pair I s :=
  (splitRows I (Single s) (Single s)).trans ((flatten I (Word s)).prodCongr (flatten I (Word s)))

theorem ports_layout (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    Wiring (ports I s) :=
  (split_layout I (Single s) (Single s)).trans
    ((flatten_layout _ _).prod (flatten_layout _ _))

theorem ports_phase (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    many I (productPhase Unit s) =
      (productPhase I s).submatrix (ports I s) (ports I s) := by
  ext x y
  by_cases e : x = y
  · subst y
    simp [many,parallel,productPhase,wave,dotProduct,χ_sum,ports,splitRows,flatten]
  · have ne := (ports I s).injective.ne e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    simp only [Matrix.submatrix_apply,productPhase,diagonal_apply_ne _ ne]
    apply prod_eq_zero (mem_univ i)
    exact diagonal_apply_ne _ hi

theorem Batch.from_phase (h : Approx (productPhase I s) (k*(Fintype.card I*q)) (k*q) η) :
    Batch I q (productPhase Unit s) k η := by
  unfold Batch
  rw [ports_phase]
  exact h.change (ports_layout _ _)

theorem product :
    ∃ c : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r : ℕ), 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q → r ≤ 8*q*Fintype.card I →
      Batch I q (productPhase Unit s) c (1/2^r) := by
  obtain ⟨c,hc⟩ := PassCost.product_phases
  refine ⟨c,?_⟩
  intro I _ _ _ q s r hs hq hn hr
  obtain ⟨p,hp,ha,_⟩ := hc I q s r hs hq hn hr
  exact Batch.from_phase ⟨_,hp,ha⟩

end HexagonV2.Words
