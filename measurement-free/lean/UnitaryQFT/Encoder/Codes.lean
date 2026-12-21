import UnitaryQFT.Encoder.Groups

/-! One fixed finite table suffices for every array length and every arithmetic precision. Both printed encoders have the distance guarantees used in the signed average. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

variable {I : Type} [Fintype I] [DecidableEq I]

def Works (r : Reader) (α : ℝ) (e : Index I) : Prop :=
  ∃ (G H : Matrix (Row r e.count) I ℤ) (E : Matrix (Extra r e.count) (Row r e.count) ℤ),
    Codes α (totalCap r) G H E ∧
    (first r e).Prints (encoder G H) (totalCap r * e.count) ∧
    (second r e.count).Prints E (totalCap r * e.count)

theorem standard_works (K : Seed) (e : Index I) (hn : 0 < e.count) :
    Works (standard K) (rate K/2) e := by
  let r := standard K
  let n := e.count
  have ht := rowCount r hn
  have hJ : 0 < (rowsOf r n).count := lt_of_lt_of_le (by positivity) ht.1
  obtain ⟨G,H,hg,hd,hz⟩ := first_prints K e hn
  obtain ⟨E,he,hf⟩ := build_prints K (rowsOf r n) hJ
  have hc : layerCap r*n ≤ totalCap r*n := by
    rw [totalCap,mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hk : cap r*(rowsOf r n).count ≤ totalCap r*n := by
    rw [totalCap,mul_assoc]
    exact Nat.mul_le_mul (by omega) ht.2
  have h₁ := hg.mono hc
  have h₂ := he.mono hk
  refine ⟨G,H,E,?_,h₁,h₂⟩
  have hη := rate_pos K
  have hb : (cutoff (rate K/2) n : ℝ) < rate K * n :=
    lt_of_le_of_lt (Nat.floor_le (by positivity : 0 ≤ rate K/2 * n))
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  have hs : Fintype.card (Row r n) = (rowsOf r n).count := (rowsOf r n).card
  refine ⟨?_,?_,?_,?_,?_,hd.toBinary ?_,hf.toBinary ?_,hz⟩
  · rw [e.card]
    exact (le_trans (show n ≤ 2*e.count by dsimp [n]; omega) (ht.1.trans ht.2)).trans hc
  · rw [e.card]
    change Fintype.card (Row r n) ≤ _
    rw [hs]
    exact ht.2.trans hc
  · rw [e.card,Fintype.card_fin]
    exact (output_le r hJ).trans hk
  · rw [e.card]
    exact h₁.arithmetic
  · rw [e.card]
    exact h₂.arithmetic
  · rw [e.card,Fintype.card_sum,e.card]
    push_cast
    apply hb.trans_le
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη.le
  · rw [e.card]
    change ((2 * cutoff (rate K/2) n : ℕ) : ℝ) < rate K * Fintype.card (Row r n)
    rw [hs]
    have hu : (2:ℝ) * n ≤ (rowsOf r n).count := by exact_mod_cast ht.1
    push_cast
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu hη.le)
    linarith

theorem uniform :
    ∃ (r : Reader) (α : ℝ), 0 < α ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (e : Index I), 0 < e.count → Works r α e := by
  obtain ⟨K⟩ := seed_exists
  exact ⟨standard K,rate K/2,half_pos (rate_pos K),fun e hn => standard_works K e hn⟩

end Encoder

end UnitaryQFT.Preprocessing.Wired
