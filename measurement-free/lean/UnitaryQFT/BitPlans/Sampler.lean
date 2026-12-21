import UnitaryQFT.BitPlans.SeedRows
import UnitaryQFT.BitPlans.Accept

/-! The sampler of Appendix J. Its two flag bits distinguish the main term, an accepted correction and rejection. There is no table of subsets. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse
variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {t : ℕ}


def samplerCost (a n k m b : ℕ) :=
  2*b + 3000000*(n*k+n+k+a+m+1)*(countWidth (n*k)+countWidth m+1)

set_option maxHeartbeats 900000 in
def sampleKey (j : Index J) (r : Index R) (q : Index K) (s t a m : ℕ)
    (hn : (cellIndex j r q).count ≤ n*k)
    {rows : Finset J → Finset R} (c : Code (rowIndicators rows) b)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) :
    Code (selector (a:=a) (m:=m) (layoutOf (cellIndex j r q) hn) s t rows)
      (samplerCost a n k m b) := by
  let e := layoutOf (cellIndex j r q) hn
  let h := seedRows e j a m c
  let v := seedOk j r q s t hn h
  let z := accepts v (seedHeight e r h) (key_bounds e hs)
  let u := (seedTag a n k m).both z
  let p := (seedIndex a n k m).both (seedGroups a n k m)
  refine (u.both p).weaken ?_
  rw [cellSize] at hn
  have hh := Nat.mul_le_mul_right (countWidth m) hn
  unfold samplerCost
  ring_nf at hh ⊢
  omega

end Code

open Encoding.Sparse
variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {t : ℕ}

theorem sampler_mean (j : Index J) (r : Index R) (q : Index K) (s : ℕ)
    (hn : (Code.cellIndex j r q).count ≤ n*k) {rows : Finset J → Finset R}
    (c : Code (rowIndicators rows) b) (V : Option (Term a J R K) → ℂ)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) :
    let e := Code.layoutOf (Code.cellIndex j r q) hn
    let p := Code.sampleKey j r q s t a m hn c hs
    p.plan.Computes (selector (a:=a) (m:=m) e s t rows) ∧
    (∑ u : Raw a n k m, value V (assignedTerm e (selector e s t rows u))) =
      (2:ℂ)^Sparse.budget a n k m * ((3/4:ℂ) *
        (V none + ∑ x ∈ terms a s t rows K, V (some x) / 2^(rows x.2.1).card)) :=
  ⟨Code.correct _, selector_mean _ s rows V hs⟩

end BitPlans

end UnitaryQFT.Preprocessing.Wired
