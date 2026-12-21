import UnitaryQFT.Classical.SeedTable
import UnitaryQFT.Classical.DyadicCost

/-! Classical generation of the refined table from a physical gate list.
We fix the subword size from the simulation cost of the original list
before choosing the number of table refinements. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT

def precision (C p : ℕ) := 4*C*(p+1)+p+1

def totalCost {n : ℕ} (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :=
  let s := subword (exponent C) p
  tabulationCost s gs + Exact.work s (precision C p) j

/-- The gate list and its diagonal error are inputs. Tabulation starts
with every pair of s-bit words and refines the cached entries to error
2^(-16B). The budget includes both path simulation and integer updates. -/
theorem short_tables (C a : ℕ) :
    ∃ j K : ℕ, ∀ {p B n : ℕ} (gs : List (Gate n)),
      let s := subword (exponent C) p
      16*divisor (exponent C) ≤ p+1 → B ≤ a*(p+1) →
      2*s ≤ n → n ≤ C*s → gs.length ≤ C*s →
      (∀ x y, ‖diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s) →
      let X := tabulate s gs j
      totalCost C p gs j ≤ K*2^p ∧
      Exact.Fits X.1 X.2 (32^j * precision C p) ∧
      ∀ x y, ‖Exact.value X.1 X.2 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B) := by
  obtain ⟨j,K,h⟩ := Exact.short_tables (exponent C) a (4*C)
  refine ⟨j,1+K,?_⟩
  intro p B n gs s hp hB hn hn' hg he X
  have hp' : 2*divisor (exponent C) ≤ p+1 := by omega
  have hs : s ≤ p+1 := (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans
    (subword_bounds hp').2.1
  have hd : 4*gs.length ≤ 4*C*(p+1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hg.trans (Nat.mul_le_mul_left _ hs))
  have hr := h p B gs.length hp hB (by omega) (raw s gs)
    (fun x y => (raw_small gs x y).mono hd) (by rwa [raw_correct])
  refine ⟨?_,hr.2⟩
  rw [add_mul,one_mul]
  exact Nat.add_le_add (tabulation_bound gs hp' hn hn' hg) hr.1

end UnitaryQFT.Preprocessing.Seed
