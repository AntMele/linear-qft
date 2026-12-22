import UnitaryQFT.Crossing.Bins

/-! The exact crossing probability is averaged over a uniform word and a signed displacement. We keep the original word so that no separate change of measure is needed. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


noncomputable section

def weight (q d : ℕ) : ℝ := ((min d (2^(q/2)):ℕ):ℝ) / 2^(q/2)
def root (b : Word q) (j : ℕ) : ℂ :=
  turn (((high b:ℝ)/2^(q/2) - j) / 2^q)

def contribution (b : Word q) (j : ℕ) : ℝ :=
  (∑ u : Word q, failureWeight (high b) u (u+j)) / 2^q

theorem zero (b : Word q) : contribution b 0 = 0 := by
  simp [contribution,failureWeight,mismatch]

theorem distance (even : q/2+q/2=q) (hl : 2 ≤ q)
    {neg : Bool} (hd : allowed q neg d) (b : Word q) :
    contribution b (residue q neg d) =
      weight q d * ‖shortMean (2^q) (root b (residue q neg d))‖^2 := by
  have hh : (∑ u : Word q, mismatch u (u+(residue q neg d:Word q))) =
      2^(q/2) * (min d (2^(q/2)):ℕ) := by
    have hc := crossings even hl (admissible hd)
    cases neg with
    | false => exact hc
    | true =>
      have he : (residue q true d:Word q) = -(d:Word q) := by
        change ((2^q-d:ℕ):Word q) = _
        rw [Nat.cast_sub (by have := admissible hd;omega : d ≤ 2^q),ZMod.natCast_self,zero_sub]
      simp_rw [he,←sub_eq_add_neg]
      exact (flip q d).trans hc
  simp only [contribution,failureWeight,transition,←sum_mul,hh,shortMean,root,kernel,weight,
    Nat.cast_pow,Nat.cast_ofNat]
  have hr : (2:ℝ)^q = 2^(q/2)*2^(q/2) := by rw [←pow_add,even]
  field_simp
  ring_nf
  simp only [hr]
  ring

def column (b : Word q) : ℝ := ∑ d ∈ range (2^q), contribution b d

theorem loss_eq (q : ℕ) : loss q = (∑ b : Word q, column b) / 2^q := by
  have he (u : Pair q) (y : Word q) :
      (if high u.1 = high y then 0 else ‖wordCoupling q (high u.2) y u.1‖^2)
      = failureWeight (high u.2) u.1 y := by
    unfold failureWeight mismatch
    split <;> simp
  have hu (b u : Word q) : (∑ w, failureWeight (high b) u w) =
        ∑ d ∈ range (2^q), failureWeight (high b) u (u+d) := by
    exact (Equiv.sum_comp (Equiv.addLeft u) (failureWeight (high b) u)).symm.trans
      (sum_word_range _)
  have hc (b : Word q) :
      column b = (∑ u : Word q, ∑ w, failureWeight (high b) u w)/2^q := by
    simp_rw [column,contribution,hu]
    rw [←sum_div,sum_comm]
  unfold loss
  simp_rw [he,hc]
  rw [Fintype.sum_prod_type,sum_comm,←sum_div,div_div]
  simp [Pair]

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
