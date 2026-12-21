import UnitaryQFT.Product.TicketComparePower
import UnitaryQFT.Product.DigitWeightData
import UnitaryQFT.Product.LabelLookup

/-! The bit of 1/j at depth h is determined by the residue of 2ʰ
modulo j. This allows all reciprocal digits to be read with linear cost,
even though an individual index may be of order s. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort
variable {n d j s q : ℕ}

theorem reciprocalBit_cost (hj : 0 < j) (hn : j ≤ 2^n) :
    Computes (fun x : Word d => reciprocalBit j x.val) (1200*(d+1)*(n+1)^2) := by
  by_cases hh : j = 1
  · simpa only [hh,reciprocalBit,if_true] using
      (Computes.proj (Projection.const (A:=Word d) true)).mono
        (Nat.zero_le (1200*(d+1)*(n+1)^2))
  have hc : ExactWord n (fun x : Word d => 2^x.val%j) (1000*d*(n+1)^2) :=
    ⟨fun _ => (Nat.mod_lt _ hj).trans_le hn, Reciprocals.power_cost d hj hn⟩
  convert (hc.test ((j+1)/2)).mono
    (by ring_nf;omega : _ ≤ 1200*(d+1)*(n+1)^2) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [reciprocalBit,if_neg hh,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem reciprocalBits_cost (hq : q = paperWidth s) (hs : 2 ≤ s) :
    Computes (fun z : Fin (degree s q) → Word (logSize s+6) =>
      fun i => reciprocalBit (i.val+1) (z i).val) (400000*s) := by
  have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hn : 2 ≤ logSize s :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by norm_num;omega)
  have hu := (paper_width_bounds (show 1 ≤ s by omega)).2.2.1
  rw [← hq] at hu
  have hl := Nat.pow_le_pow_left hn 4
  have hq' : 4 ≤ q := by norm_num at hl; omega
  have hd : degree s q ≤ s :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le (4*s) q).trans
      (by rw [mul_comm q s]; nlinarith : 4*s ≤ q*s)) (by omega)
  apply Computes.mono (a:=Fintype.card (Fin (degree s q)) *
    (1200*(logSize s+6+1)*(logSize s+1)^2))
  · apply Computes.assemble
    intro i
    exact (reciprocalBit_cost (d:=logSize s+6) (n:=logSize s)
      (by omega : 0 < i.val+1) (by omega)).pre (get_proj i)
  rw [Fintype.card_fin]
  calc
    _ ≤ degree s q * (1200*(8*logSize s)*(2*logSize s)^2) := by gcongr <;> omega
    _ = 38400*(degree s q * (logSize s)^3) := by ring
    _ ≤ 38400*(4*s) := by
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
        ((paper_width_bounds (show 1 ≤ s by omega)).2.2.2.2.1.trans_eq hq.symm)).trans
        (Nat.div_mul_le_self (4*s) q))
    _ ≤ _ := by omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
