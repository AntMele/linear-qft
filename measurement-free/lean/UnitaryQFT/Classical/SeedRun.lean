import UnitaryQFT.Classical.SeedPhysical
import UnitaryQFT.Classical.DyadicRun
import UnitaryQFT.Product.DigitLinear

/-! The complete two-word table computation, with counters for the
initial simulation and the subsequent exact arithmetic. The theorem
does not charge for obtaining the initial gate list. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT Exact.Run
variable {n : ℕ}

def first (s : ℕ) (gs : List (Gate n)) : Charged (Exact.Data s) :=
  store fun x y =>
    let z := simulate gs (pairBits n x y) (pairBits n x y)
    ⟨z.num,z.cost⟩

theorem first_out (s : ℕ) (gs : List (Gate n)) : (first s gs).out = raw s gs := by
  rw [first,store_out]
  rfl

theorem first_cost (s : ℕ) (gs : List (Gate n)) :
    (first s gs).cost = tabulationCost s gs := by
  rw [first,store_cost _ (fun x y => cost gs (pairBits n x y) (pairBits n x y))]
  rw [tabulationCost,sq]

def generate (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    Charged (Exact.Data (subword (exponent C) p) × ℕ) :=
  let A := first (subword (exponent C) p) gs
  let R := tables (32^j * precision C p + 2) A.out gs.length j
  ⟨R.out,A.cost+R.cost⟩

theorem generate_out (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    (generate C p gs j).out = tabulate (subword (exponent C) p) gs j := by
  simp only [generate,first_out,Exact.Run.correct,tabulate]

theorem generate_cost (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    (generate C p gs j).cost = totalCost C p gs j := by
  simp only [generate, first_cost, Exact.Run.count, totalCost, Exact.work]

/-- Choose the subword size once. For every fixed accuracy multiplier
there is a fixed count of updates giving the desired precision within
a linear total bit budget. The input lists exist by the product phase
construction. This statement concerns the cost after the list is given. -/
theorem seed_tables :
    ∃ C : ℕ, ∀ a : ℕ, ∃ j K : ℕ, ∀ {p B : ℕ},
      16*divisor (exponent C) ≤ p+1 → B ≤ a*(p+1) →
      let s := subword (exponent C) p
      ∃ n : ℕ, 2*s ≤ n ∧ n ≤ C*s ∧ ∃ gs : List (Gate n), gs.length ≤ C*s ∧
      let R := generate C p gs j
      R.cost ≤ K*2^p ∧
      Exact.Fits R.out.1 R.out.2 (32^j * precision C p) ∧
      ∀ x y, ‖Exact.value R.out.1 R.out.2 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B) := by
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  refine ⟨2+2*g,fun a => ?_⟩
  obtain ⟨j,K,hK⟩ := physical_tables hg a
  refine ⟨j,K,?_⟩
  intro p B hp hB s
  obtain ⟨n,hn,hn',gs,hl,hr⟩ := hK hp hB
  refine ⟨n,hn,hn',gs,hl,?_⟩
  simp only [generate_out, generate_cost]
  exact hr

end UnitaryQFT.Preprocessing.Seed
