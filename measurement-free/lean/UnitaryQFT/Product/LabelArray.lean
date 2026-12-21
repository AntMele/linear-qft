import UnitaryQFT.Product.LabelCost
import UnitaryQFT.Product.TinyFlags

/-! Computing all the records in the Taylor expansion takes a linear
number of gates, including the cost of restoring the work qubits. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding

variable {s p q : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def headers (p q : ℕ) (z : R → Padded s) : R → Header s :=
  fun i => header p q (z i)

theorem header_width (s : ℕ) : width (Header s) = 3*logSize s+5 := by
  simp only [Header,width_prod,width_word,width_bool]
  omega

omit [DecidableEq R] in
theorem label_budget (hq : q = paperWidth s) (hR : Fintype.card R ≤ degree s q) :
    Fintype.card R*(logSize s+1) ≤ 8*s := by
  have he : logSize s ≤ q := by
    rw [hq]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (Nat.le_pow_clog (by decide) _)
  have hpos : 0 < q := by rw [hq,paperWidth]; positivity
  have hm := (Nat.mul_le_mul_right q hR).trans (Nat.div_mul_le_self (4*s) q)
  have := Nat.mul_le_mul_left (Fintype.card R) (show logSize s+1 ≤ q+q by omega)
  rw [Nat.mul_add _ q] at this
  omega

theorem headers_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hR : Fintype.card R ≤ degree s q) :
    Computes (headers (R:=R) (s:=s) p q) (288000*s) := by
  have hc : ∀ i : R, Computes (fun z : R → Padded s => headers p q z i)
      (36000*(logSize s+1)) := by
    intro i
    exact (header_cost hp hq hs).pre
      (show Projection (fun z : R → Padded s => z i) from fun j => .inr ⟨(i,j),fun _ => rfl⟩)
  apply (Computes.assemble (f:=headers p q) hc).mono
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 36000 (label_budget hq hR) |>.trans (by omega)

variable [DecidableEq (R → Padded s)] [DecidableEq (R → Header s)]
theorem headers_gates (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hR : Fintype.card R ≤ degree s q) :
    Gates 3 (move (write (headers (R:=R) (s:=s) p q))) (288040*s) (288040*s) := by
  have hc := copy_compute (headers_cost hp hq hs hR)
  rw [width_array,header_width] at hc
  have h : Fintype.card R*(3*logSize s+5) ≤ 5*(8*s) := (Nat.mul_le_mul_left (Fintype.card R)
    (show 3*logSize s+5 ≤ 5*(logSize s+1) by omega)).trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 5 (label_budget hq hR))
  exact hc.mono (by omega) (by omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
