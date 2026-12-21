import UnitaryQFT.Decoder.PadCost
import UnitaryQFT.Encoding.GroupBitsTests
import UnitaryQFT.Encoding.CompareCounts

/-! The terminal decoder accepts a message bit when more than l of
its 2l+1 copies are set. A counter wide enough to store the full
weight prevents overflow, including on inputs outside the promise. -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Encoding

theorem majority_count (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) :
    let n := 2*l+1
    let d := countWidth n
    Computes (fun x => indicator (Repeat.decode (I:=I) l (support x)))
      (Fintype.card I * (n * addBudget d + (282*d+289) + 10)) := by
  intro n d
  apply Computes.assemble
  intro i
  have hp : Projection (fun x : I × Repeat.Copies l → Bool => fun j => x (i,j)) :=
    fun p => .inr ⟨((i,p.1),p.2),fun _ => rfl⟩
  have hh : Fintype.card (Repeat.Copies l) < 2^d := by
    rw [Fintype.card_fin]
    exact (width_count n).2.1
  have hc := (Computes.atMost hp l hh).negate
  rw [Fintype.card_fin] at hc
  convert hc using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [indicator,Repeat.decode,support,Nat.succ_le_iff]

theorem majority_cost (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) :
    Computes (fun x => indicator (Repeat.decode (I:=I) l (support x)))
      (10000 * Fintype.card I * (2*l+1)^2) := by
  apply (majority_count I l).mono
  rw [mul_comm 10000, mul_assoc]
  apply Nat.mul_le_mul_left
  unfold addBudget
  have h := (width_count (2*l+1)).1
  nlinarith [Nat.mul_le_mul_left (2*l+1) h]

end UnitaryQFT.Voting
