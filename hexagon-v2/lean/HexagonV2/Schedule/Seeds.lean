import HexagonV2.Schedule.Inverse
import HexagonV2.Schedule.Register
import HexagonV2.Erase.Family

/-!
# Parallel word preparations and their inverses

The schedules use the same physical H, T and CNOT gates as the
single-word generator. The number of rows does not multiply the depth.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}

open HexagonV2.Checks HexagonV2.Erase LinearQFT.Circuit
variable {I A : Type} [Fintype I] [DecidableEq I] [Reg A]
  {w s q C : ℕ} {U : Sq A}

theorem Printed.mono (h : Printed I A U w k d) (hk : k ≤ m) (hd : d ≤ t) :
    Printed I A U w m t := by
  obtain ⟨L,e,he,hl,⟨ls,hf,ha,hb⟩,hr⟩ := h
  exact ⟨L,e,he,hl.trans hk,⟨ls,hf,ha,hb.trans hd⟩,hr⟩

theorem Printed.adjoint (h : Printed I A U w k d) :
    Printed I A Uᴴ w (7*k) (7*d) := by
  obtain ⟨L,e,he,hl,hd,hr⟩ := h
  have hh : Placed univ (run L) k d := ⟨L,rfl,fun _ _ => subset_univ _,hl,hd⟩
  obtain ⟨L',hh',_,hl',hd'⟩ := hh.inverse
  refine ⟨L',e,he,hl',hd',?_⟩
  rw [hh',← Matrix.conjTranspose_submatrix,hr,parallel_adjoint]

omit [DecidableEq I] in
theorem seeds {p : Ingredients I s} (h : p.budget q C) (J : Type) [Fintype J] [DecidableEq J] :
    let w := Fintype.card J * (s + p.a)
    let U := wordUnit p.gates
    Printed J (Word s × Word p.a) U w (Fintype.card J * (C*q)) (C*q) ∧
    Printed J (Word s × Word p.a) Uᴴ w (7*(Fintype.card J * (C*q))) (7*(C*q)) := by
  have he := copies J p.gates (layout (a:=p.a) (plainWires s)) (serial _ h.2.2.2)
  have hc := he.mono (Nat.mul_le_mul_left (Fintype.card J) h.2.2.2) le_rfl
  exact ⟨hc,hc.adjoint⟩

def Stages (p : Ingredients I s) (P L c : ℕ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J],
    Fintype.card J ≤ Fintype.card I + Fintype.card p.J →
    ∃ w ≤ c*P,
      Printed J (Word s × Word p.a) (wordUnit p.gates) w (c*P) (c*L) ∧
      Printed J (Word s × Word p.a) (wordUnit p.gates)ᴴ w (c*P) (c*L)

end HexagonV2.Schedule
