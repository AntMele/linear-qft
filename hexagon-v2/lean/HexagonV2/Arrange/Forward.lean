import HexagonV2.Arrange.Actions

/-!
# Gate and depth bounds for the input arithmetic
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def selected (x : Two q g) (i : Fin g) : Saved q := (x.1 i.castSucc,x.2 i)

theorem selected_cost (q g : ℕ) :
    Computes (selected (q:=q) (g:=g)) (19*(g*q)) 9 := by
  have h := ((take_cost (Word q) (Fin.castSucc_injective g)).tensor
    (Computes.copy (Row q g))).output (split_layout _ _ _).symm
  exact h.mono (by simp only [Row,width_array,Fintype.card_fin,width_word]; omega)
    (by omega)

theorem prepend_cost (g : ℕ) :
    Computes (fun x : Fin g → Bool => (Fin.cons false x : Fin (g+1) → Bool)) (10*(g+1)) 9 := by
  let s : Fin (g+1) → Option (Fin g) := Fin.cases none some
  have hi : ∀ i j k, s i = some k → s j = some k → i = j := by
    intro i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [s]
    rintro rfl rfl
    rfl
  have h := (Pick.cells Bool s hi).compute
  rw [width_array,width_bool,Fintype.card_fin,mul_one] at h
  apply h.change
  intro x
  funext i
  cases i using Fin.cases <;> simp [s]

theorem label_cost :
    ∃ c, ∀ q g : ℕ, Computes (fun x : Two q g => labels x.1 x.2)
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨d,hd⟩ := wrap_cost
  refine ⟨d+40,?_⟩
  intro q g
  have h := ((selected_cost q g).seq ((hd q).rows (Fin g))).seq (prepend_cost g)
  apply (h.change ?_).mono
  · rw [Fintype.card_fin]; ring_nf; omega
  · ring_nf; omega
  · intro x
    funext i
    cases i using Fin.cases <;> simp [labels,selected]

theorem advance_cost :
    ∃ c, ∀ q g : ℕ, Computes (advance (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨a,ha⟩ := label_cost
  obtain ⟨b,hb⟩ := bias_cost
  refine ⟨a+b+500,?_⟩
  intro q g
  have p := ((Pick.fst (Row q (g+1)) (Row q g)).compute.fork (ha q g)).output
    (split_layout _ _ _).symm
  have h := (p.seq ((hb q false).rows (Fin (g+1)))).fork
    ((selected_cost q g).seq ((read_cost q).rows (Fin g)))
  exact h.mono (by simp only [Row,width_array,width_word,Fintype.card_fin]; ring_nf; omega)
    (by ring_nf; omega)

end HexagonV2.Arrange
