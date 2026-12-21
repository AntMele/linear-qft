import UnitaryQFT.Classical.SeedAxes
import UnitaryQFT.Classical.RadPhase
import UnitaryQFT.Classical.ScalarSeed
import UnitaryQFT.Classical.Enumerate
import UnitaryQFT.Classical.WordList

/-! A computable choice of the physical lists for the two-word tables.
The exact predicate checks only the diagonal entries needed by the table
calculation. It does not certify the action on any other output wire.
The bit budget starts after the exhaustive search has returned the list. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT
variable {n s C : ℕ}

def close (s : ℕ) (z : Scalar n) : Bool :=
  let r := Rad.rat ((1 / 2^s : ℚ)^2)
  (r - (z.re*z.re + z.im*z.im)).nonneg

theorem close_iff (s : ℕ) (z : Scalar n) : close s z = true ↔ ‖z.val‖ ≤ 1/(2:ℝ)^s := by
  rw [close,Rad.nonneg_iff,Rad.val_sub',Rad.val_rat,Rad.val_add',Rad.val_mul',Rad.val_mul',
    sub_nonneg]
  push_cast
  rw [←sq_le_sq₀ (norm_nonneg z.val) (by positivity),Complex.sq_norm]
  rfl

def checkDiagonal (s : ℕ) (gs : List (Gate n)) : Bool :=
  (words s).all fun x => (words s).all fun y =>
    let z := pairBits n x y
    close s ((exactRun (Nat.succ_pos s) gs z z).sub ((angleUnit s).power (4*(x*y).val)))

theorem checkDiagonal_iff (s : ℕ) (gs : List (Gate n)) :
    checkDiagonal s gs = true ↔ ∀ x y, ‖diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s := by
  simp only [checkDiagonal,List.all_eq_true,mem_words,forall_const,close_iff,
    Scalar.val_sub,exactRun_val,Scalar.val_power,angleUnit_pow,diagonal]

def feasible (C s n : ℕ) : Bool :=
  decide (2*s ≤ n) && (Search.enumerate n (C*s)).any (checkDiagonal s)

theorem feasible_iff (C s n : ℕ) :
    feasible C s n = true ↔ 2*s ≤ n ∧
      ∃ gs : List (Gate n), gs.length ≤ C*s ∧ checkDiagonal s gs = true := by
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Search.mem_enumerate]

def selectedWidth (C s : ℕ) : ℕ :=
  ((List.range (C*s+1)).find? (feasible C s)).getD 0

def select (C s : ℕ) : List (Gate (selectedWidth C s)) :=
  Search.find (selectedWidth C s) (C*s) (checkDiagonal s)

theorem select_spec
    (h : ∃ n : ℕ, 2*s ≤ n ∧ n ≤ C*s ∧ ∃ gs : List (Gate n), gs.length ≤ C*s ∧
      ∀ x y, ‖diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s) :
    2*s ≤ selectedWidth C s ∧ selectedWidth C s ≤ C*s ∧ (select C s).length ≤ C*s ∧
      ∀ x y, ‖diagonal s (select C s) x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s := by
  have hw : selectedWidth C s ≤ C*s ∧ feasible C s (selectedWidth C s) = true := by
    unfold selectedWidth
    cases he : (List.range (C*s+1)).find? (feasible C s) with
    | none =>
      obtain ⟨n,hn,hn',gs,hg,hc⟩ := h
      have hh := (List.find?_eq_none.mp he) n (List.mem_range.mpr (by omega))
      exact False.elim (hh ((feasible_iff _ _ _).mpr ⟨hn,gs,hg,(checkDiagonal_iff _ _).mpr hc⟩))
    | some n =>
      have hn := List.mem_range.mp (List.mem_of_find?_eq_some he)
      exact ⟨Nat.le_of_lt_succ hn,List.find?_some he⟩
  obtain ⟨hlo,hpass⟩ := (feasible_iff _ _ _).mp hw.2
  obtain ⟨hg,hc⟩ := Search.find_spec hpass
  exact ⟨hlo,hw.1,hg,(checkDiagonal_iff _ _).mp hc⟩

/-- All arguments are natural numbers. The list is found by enumeration
and is not supplied as input. The returned counter records only the
subsequent simulation and refinement, including the final axis copy. -/
def selectedTable (C p j : ℕ) :=
  finish C p (select C (subword (exponent C) p)) j

/-- For sufficiently large P = 2^p the selected list yields the stated
two-word tables at B = 2q, with O(P) work after list selection. -/
theorem selected_word_tables :
    ∃ C j K : ℕ, ∀ {p : ℕ}, 16*divisor (exponent C) ≤ p+1 →
      let s := subword (exponent C) p
      let q := Dyadic.wordWidth p
      let R := selectedTable C p j
      let F := Exact.value R.out.1 R.out.2
      2 ∣ s ∧ s ∣ q ∧ (2^s)^10 ≤ 2^p ∧
      2*s ≤ selectedWidth C s ∧ selectedWidth C s ≤ C*s ∧ (select C s).length ≤ C*s ∧
      R.cost ≤ K*2^p ∧ Exact.Fits R.out.1 R.out.2 (32^j * precision C p) ∧
      (∀ x, F x 0 = 1 ∧ F 0 x = 1) ∧
      ∀ x y, ‖F x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*(2*q)) := by
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  let C := 2+2*g
  obtain ⟨j,K,hK⟩ := short_tables C 1024
  refine ⟨C,j,3*K,?_⟩
  intro p hp s q R F
  have hp' : 2*divisor (exponent C) ≤ p+1 := by omega
  obtain ⟨hs,hq,_⟩ := subword_packing hp'
  have hb : 2*q ≤ 1024*(p+1) := by have := (Dyadic.word_range p).2; unfold q; omega
  have hs' : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn,hn',hl,he⟩ := select_spec (physical hg hs')
  have ht := hK (select C s) hp hb hn hn' hl he
  refine ⟨hs,hq,(simulation_exponents hp').2,hn,hn',hl,?_⟩
  have ha : (generate C p (select C s) j).cost ≤ K*2^p := by
    rw [generate_cost]; exact ht.1
  refine ⟨(finish_cost _ _ _ _).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha),?_⟩
  dsimp only [F,R,selectedTable]
  rw [finish_out,generate_out]
  refine ⟨axisCell_fits ht.2.1,?_,?_⟩
  · intro x
    simp [Exact.value,axisCell_val]
  · intro x y
    simp only [Exact.value,axisCell_val]
    split
    · next h0 =>
      rcases h0 with rfl|rfl <;> simp
    · exact ht.2.2 x y

end UnitaryQFT.Preprocessing.Seed
