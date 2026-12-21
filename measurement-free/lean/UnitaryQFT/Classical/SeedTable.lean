import UnitaryQFT.Classical.Seed
import UnitaryQFT.Classical.DyadicTable

/-! Initial tabulation of a two-word seed. The first s wires hold the
first word and the next s wires hold the second, least significant
bit first. All remaining wires are zero on input and output. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT
variable {n s p C : ℕ}

def pairBits (n : ℕ) (x y : Word s) (i : Fin n) : Bool :=
  if i.val < s then x.val.testBit i.val
  else if i.val < 2*s then y.val.testBit (i.val-s) else false

theorem pair_left (h : 2*s ≤ n) (x y : Word s) (i : Fin s) :
    pairBits n x y ⟨i.val,by omega⟩ = bit x i := by
  simp [pairBits,bit,i.isLt]

theorem pair_right (h : 2*s ≤ n) (x y : Word s) (i : Fin s) :
    pairBits n x y ⟨s+i.val,by omega⟩ = bit y i := by
  simp [pairBits,bit,show s+i.val < 2*s by omega]

theorem pair_clean (x y : Word s) (i : Fin n) (h : 2*s ≤ i.val) :
    pairBits n x y i = false := by
  simp [pairBits,show ¬i.val < s by omega,not_lt.mpr h]

def raw (s : ℕ) (gs : List (Gate n)) : Exact.Data s :=
  fun x y => eval gs (pairBits n x y) (pairBits n x y)

noncomputable def diagonal (s : ℕ) (gs : List (Gate n)) : Table.Data s :=
  fun x y => run gs (pairBits n x y) (pairBits n x y)

theorem raw_correct (s : ℕ) (gs : List (Gate n)) :
    Exact.value (raw s gs) gs.length = diagonal s gs :=
  funext fun _ => funext fun _ => correct _ _ _

theorem raw_small (gs : List (Gate n)) (x y : Word s) :
    (raw s gs x y).Small (4*gs.length) := small _ _ _

/-- Only the initial table calls the path simulator. Later updates
use the signed integers stored by the preceding round. -/
def tabulate (s : ℕ) (gs : List (Gate n)) (j : ℕ) : Exact.Data s × ℕ :=
  Exact.iterate (raw s gs) gs.length j

theorem tabulate_correct (s : ℕ) (gs : List (Gate n)) (j : ℕ) :
    Exact.value (tabulate s gs j).1 (tabulate s gs j).2 =
      (Table.iterate (diagonal s gs) j).1 := by
  rw [tabulate,Exact.iterate_correct,raw_correct]

def tabulationCost (s : ℕ) (gs : List (Gate n)) := 2^s * 2^s * work gs

theorem tabulation_count (s : ℕ) (gs : List (Gate n)) :
    (∑ x : Word s, ∑ y : Word s, (simulate gs (pairBits n x y) (pairBits n x y)).cost) =
      tabulationCost s gs := by
  simp [tabulationCost, cost, Word, ZMod.card, mul_assoc]

def exponent (C : ℕ) := 10*C+30

theorem tabulation_bound (gs : List (Gate n)) (hp : 2*divisor (exponent C) ≤ p+1)
    (hw : 2*subword (exponent C) p ≤ n)
    (hn : n ≤ C*subword (exponent C) p)
    (hg : gs.length ≤ C*subword (exponent C) p) :
    tabulationCost (subword (exponent C) p) gs ≤ 2^p := by
  have hs := (subword_bounds hp).1
  refine le_trans ?_ ((table_exp gs (by omega) hn hg).trans (simulation_exponents hp).1)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show subword (exponent C) p ≤ n by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul he he)

end UnitaryQFT.Preprocessing.Seed
