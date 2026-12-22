import HexagonV2.Arithmetic.Vector
import HexagonV2.Arithmetic.Test
import HexagonV2.Checks.Circuit

/-!
# Computing the rejection flag

Compute every comparison in parallel and reduce the flags by the
balanced counting tree. The common encoding is computed only once.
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
  {t : ℕ}

theorem one_report (hc : Tester C) (A R : Type) [Reg A] [Reg R] [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] :
    Computes (fun x : A × A × R => decide (x.2 ≠ (x.1,zeros R)))
      ((C+70)*(width A+width R+1)) ((C+70)*(Nat.clog 2 (width A+width R)+1)) := by
  have ha := ((Computes.copy A).fork (Computes.zero A R)).onFirst (A × R)
  have hb := (Computes.copy (A × R)).onSecond A
  have hh := (ha.fork hb).seq (unequal_cost hc (A × R))
  refine hh.mono ?_ ?_ <;> simp only [width_prod] <;> ring_nf <;> omega

theorem all_reports (hc : Tester C) (J R : Type) [Reg R] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (s : ℕ) :
    Computes (fun x : ListWord J s × Probes J s R =>
      reports (fun j => (x.1 j,zeros R)) x.2)
      (Fintype.card J*((C+70)*(s+width R+1))) ((C+70)*(Nat.clog 2 (s+width R)+1)) := by
  have hh := ((one_report hc (Word s) R).rows J).input (split_layout J (Word s) (Word s × R)).symm
  rw [width_word] at hh
  exact hh.change (fun _ => funext (fun _ => rfl))

def costG (g C K m : ℕ) := g+K*m*9+K*((C+70)*(m+1))+C*(K+1)+18
def costD (d C K m : ℕ) := d+9+(C+70)*(Nat.clog 2 m+1)+C*(Nat.clog 2 K+1)+18

theorem reject (h : Computes (encode (s:=s) E) g d) (hc : Tester C) :
    Computes (fun z : ListWord I s × Arena I J s R =>
      !accept t (encode E z.1) (zeros R) z.2.2)
        (costG g C (Fintype.card J) (s+width R)) (costD d C (Fintype.card J) (s+width R)) := by
  have ha := h.onFirst (Arena I J s R)
  have hb := ((Computes.copy (Probes J s R)).onSecond (ListWord I s)).onSecond (ListWord I s)
  have hh := ((((ha.fork hb).seq (all_reports hc J R s)).seq (hc J t)).seq negate)
  simp only [Probes,width_array,width_prod,width_word] at hh
  exact hh.change (fun _ => rfl)

end HexagonV2.Arithmetic
