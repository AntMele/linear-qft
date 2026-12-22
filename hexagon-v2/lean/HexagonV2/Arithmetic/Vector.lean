import HexagonV2.Arithmetic.Budget
import HexagonV2.Physical.Control
import HexagonV2.Checks.Kick

/-!
# Arithmetic on all rows, including the phase kick

Compute the transposed encoding of the probe values, shift all
data words in parallel, and then reverse the encoding.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks HexagonV2.Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Matrix J I ℤ} {B C : ℕ}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {D : Matrix K J ℤ} {F : Matrix K I ℤ} {e p q : ℕ}
open UnitaryQFT.Batch

variable {R : Type} [Reg R] [Fintype R] [DecidableEq R]

theorem add_rows (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    Moves (fun z : ListWord I s × ListWord I s => (z.1,z.2+z.1))
      (Fintype.card I*(378*s+10)) (378*s+9) := by
  have hh := Moves.rows (I:=I) (F:=fun _ => fun z : Saved s => (z.1,z.2+z.1))
    (fun _ => plus_word s)
  exact (hh.view (split_layout I (Word s) (Word s)).symm).change (fun _ => rfl)

theorem sub_rows (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    Moves (fun z : ListWord I s × ListWord I s => (z.1,z.2-z.1))
      (7*(Fintype.card I*(378*s+10))) (7*(378*s+9)) := by
  obtain ⟨r,hr,he⟩ := (add_rows I s).inverse
  apply hr.change
  rintro ⟨x,y⟩
  simpa using he (x,y-x)

theorem kick_cost (h : Computes (encode (s:=s) Eᵀ) g d) :
    Moves (kick E s R)
      (37*g+7*(Fintype.card I*(378*s+10))) (16*d+18+7*(378*s+9)) := by
  have hm := (h.onFirst (J → R)).input (split_layout J (Word s) R)
  have hc := hm.act (k:=fun x y => y-x) (sub_rows I s)
  exact (hc.view (Wiring.comm (ListWord I s) (Probes J s R))).change (fun _ => rfl)

end HexagonV2.Arithmetic
