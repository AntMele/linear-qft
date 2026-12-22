import HexagonV2.Lookup.Checks
import HexagonV2.Ports.Fields
import HexagonV2.Factorial.Slots
import HexagonV2.Atoms.Encoding

/-!
# Fixed shifts and truncated subtraction

The intermediate words have eight times the address width. Shifts
and divisions by powers of two select distinct input wires. A
comparison clears a negative subtraction result to implement
natural subtraction on every input, including a rejected label.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- The gate and depth budget for work on a single slot. -/
abbrev Linear (p c : ℕ) (f : A → B) := Cost (p+1) (p+1) c f

abbrev Wide (p : ℕ) := Word (8*p)

def down (D : ℕ) (x : Word s) : Word s := (x.val / 2^D : ℕ)

def up (k w : ℕ) (x : Word s) : Word w := (2^k * x.val : ℕ)

theorem down_pick (D s : ℕ) : Pick (down (s:=s) D) := by
  let f (i : Fin s) := if h : i.val + D < s then some (⟨i.val+D,h⟩ : Fin s) else none
  apply Pick.of_bits (A:=Word s) (B:=Word s) f
  · intro i j k
    unfold f
    split <;> split <;> simp
    intro hi hj
    exact Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val s) (hi.trans hj.symm)))
  · intro x i
    change bit (((x.val / 2^D : ℕ) : Word s)) i.val =
      ((f i).map (fun j => bit x j.val)).getD false
    rw [bit_cast _ i.isLt,Nat.testBit_div_two_pow]
    change bit x (i.val+D) = _
    unfold f
    split
    · rfl
    · rw [bit_high x (by omega)]; rfl

theorem up_pick (k s w : ℕ) : Pick (up (s:=s) k w) := by
  let f (i : Fin w) :=
    if h : k ≤ i.val ∧ i.val-k < s then some (⟨i.val-k,h.2⟩ : Fin s) else none
  apply Pick.of_bits (A:=Word s) (B:=Word w) f
  · intro i j t
    unfold f
    split <;> split <;> simp
    intro hi hj
    have := congrArg (@Fin.val s) (hi.trans hj.symm)
    dsimp at this
    exact Fin.ext (by omega)
  · intro x i
    change bit (((2^k*x.val : ℕ) : Word w)) i.val =
      ((f i).map (fun j => bit x j.val)).getD false
    rw [bit_cast _ i.isLt,Nat.testBit_two_pow_mul]
    by_cases h : k ≤ i.val
    · rw [decide_eq_true h,Bool.true_and]
      change bit x (i.val-k) = _
      unfold f
      split
      · rfl
      · rw [bit_high x (by omega)]; rfl
    · rw [decide_eq_false h,Bool.false_and]
      simp [f,h]

def compareCost (c : ℕ) :=
  ∀ p : ℕ, Linear p c (Arithmetic.verdict (s:=8*p))

theorem compare_exists : ∃ c : ℕ, compareCost c := by
  obtain ⟨c,hc⟩ := Arithmetic.comparison_cost
  refine ⟨c*8,fun p => ?_⟩
  apply Cost.of_comp (hc (8*p))
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  · have := (Arithmetic.round_length (8*p)).2
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

def clipped (z : Wide p × Wide p) : Wide p := ((z.1.val - z.2.val : ℕ) : Wide p)

def ClipCost (c : ℕ) :=
  ∀ p : ℕ, Linear p c (clipped (p:=p))

theorem clip_exists : ∃ c : ℕ, ClipCost c := by
  obtain ⟨c,hc⟩ := compare_exists
  obtain ⟨a,ha⟩ := Scan.adder
  obtain ⟨t,ht⟩ := mux_cost
  refine ⟨?v,fun p => ?_⟩
  swap
  have hs := Scale.word p
  have hw : width (Wide p) ≤ 8*(p+1) := by rw [width_word]; omega
  have hsub : Linear p (a*8) (Scan.result (n:=8*p) true) := by
    apply Cost.of_comp (ha true _)
    · rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    · have := (Arithmetic.round_length (8*p)).2
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have he := ((hc p).fst hs).seq (Cost.single hs Arithmetic.negate)
  have hv := (he.fork hsub).seq (Cost.masked ht hs hw)
  refine hv.change ?_
  rintro ⟨x,y⟩
  by_cases h : x.val < y.val
  · simp [Arithmetic.verdict,keep,h,clipped,Nat.sub_eq_zero_of_le h.le,Wide]
  · simp [Arithmetic.verdict,keep,h,clipped,Scan.result,Nat.cast_sub (le_of_not_gt h)]

end HexagonV2.Ports
