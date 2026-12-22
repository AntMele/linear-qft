import HexagonV2.Schedule.Array

/-!
# Physical registers for whole arrays

A layout places bits on wires without computing any Boolean function.
The tensor product theorem extends to every such layout, including
the two registers of each word preparation.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}
open LinearQFT.Circuit
variable {I : Type} [Fintype I] [DecidableEq I] (e : (I × Fin m) ≃ Fin n)


variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]

theorem grid_layout : Wiring (grid e) := by
  rintro ⟨j,_⟩
  obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective j
  exact ⟨(i,t,()),fun x => grid_read e x i t⟩

def stack (f : A ≃ Precision.Bits m) : (I → A) ≃ Precision.Bits n :=
  (Equiv.piCongrRight (fun _ => f)).trans (grid e)

omit [Fintype A] [DecidableEq A] in
theorem stack_layout {f : A ≃ Precision.Bits m} (h : Wiring f) : Wiring (stack e f) := by
  apply Wiring.trans _ (grid_layout e)
  rintro ⟨i,j⟩
  obtain ⟨l,hl⟩ := h j
  exact ⟨(i,l),fun x => hl (x i)⟩

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem stack_correct (f : A ≃ Precision.Bits m) (gs : List (Gate m)) (h : Scheduled gs d) :
    ∃ L : List (Gate n), L.length ≤ Fintype.card I * gs.length ∧ Scheduled L d ∧
      (run L).submatrix (stack e f) (stack e f) =
        LinearQFT.parallel (fun _ : I => (run gs).submatrix f f) := by
  obtain ⟨L,hl,hd,he⟩ := array e (fun _ => gs) (fun _ => h)
  refine ⟨L,by simpa using hl,hd,?_⟩
  ext x y
  exact congrArg (fun M => M (f ∘ x) (f ∘ y)) he

def locations (I : Type) [Fintype I] (m : ℕ) :
    (I × Fin m) ≃ Fin (Fintype.card I * m) :=
  Fintype.equivFinOfCardEq (by simp)

def Printed (I A : Type) [Fintype I] [DecidableEq I] [Reg A] (U : Sq A) (w k d : ℕ) :=
  ∃ (L : List (Gate w)) (e : (I → A) ≃ Precision.Bits w), Wiring e ∧
    L.length ≤ k ∧ Scheduled L d ∧ (run L).submatrix e e = LinearQFT.parallel (fun _ : I => U)

omit [Fintype A] [DecidableEq A] in
theorem copies (I : Type) [Fintype I] [DecidableEq I] (gs : List (Gate m))
    {f : A ≃ Precision.Bits m} (hf : Wiring f) (h : Scheduled gs d) :
    Printed I A ((run gs).submatrix f f) (Fintype.card I * m) (Fintype.card I * gs.length) d := by
  obtain ⟨L,hl,hd,he⟩ := stack_correct (locations I m) f gs h
  exact ⟨L,_,stack_layout _ hf,hl,hd,he⟩

end HexagonV2.Schedule
