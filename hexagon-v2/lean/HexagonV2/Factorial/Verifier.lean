import HexagonV2.Factorial.Bridges

/-!
# The complete predicate for a group of rows

The local checks and the verified sort use the same draws. The sorter
also returns the mask whose price must be subtracted when charging the
term. Replacing the draws by zeros gives the same mask.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def panel (x : Source p H) : Row p H := (x.1.2.2,x.2)

def testRow (x : Source p H) : Bool := !x.1.1 || decide (localOK (panel x))

def testAll (x : Batch n p H) : Bool := decide (∀ i, testRow (x.1 i,x.2 i) = true)

def testLinks (y : Table (Payload p) n) : Bool := decide (adjacent guardPair y)

def accept (z : Bool × Bool × Bool) : Bool := z.1 && z.2.1 && z.2.2

abbrev SortingRows (n p w c : ℕ) := Sorter (Payload p) indexKey n w c

def routeMask (S : SortingRows n p w c) (hH : 0 < H) (x : Fin n → Meta p) :=
  S.mask (packets hH (x,zeros (Fin n → Draws p H)))

def routeBits (S : SortingRows n p w c) (hH : 0 < H) (x : Batch n p H) :=
  S.expected (packets hH x)

def verify (S : SortingRows n p w c) (hH : 0 < H) (input : Batch n p H × S.Coins) :
    Bool × S.Coins :=
  let v := S.run (packets hH input.1, input.2)
  (accept (v.2.1, testAll input.1, testLinks v.1), v.2.2)

theorem all_iff (j J : Counts g p) (addr : Labels g n p) (z : Fin n → Draws p H) :
    testAll (describe j J addr,z) = true ↔
      ∀ t r i, addr t = some (r,i) → localOK (row j J i r (z t)) := by
  rw [testAll, decide_eq_true_eq]
  constructor
  · intro h t R i ht
    simpa [testRow, panel, describe, row, ht] using h t
  · intro h t
    cases ht : addr t with
    | none => simp [testRow, describe, ht]
    | some x =>
      obtain ⟨R,i⟩ := x
      simpa [testRow, panel, describe, row, ht] using h t R i ht

theorem mask_eq (S : SortingRows n p w c) (hH : 0 < H) (x : Batch n p H) :
    routeMask S hH x.1 = S.mask (packets hH x) :=
  S.fixed _ _ (packets_same hH x.1 _ x.2)

theorem verify_correct (S : SortingRows n p w c) (hH : 0 < H) (x : Batch n p H)
    (coins : S.Coins) (hf : Fits (routeMask S hH x.1) (routeBits S hH x) coins) :
    (verify S hH (x,coins)).2 = routeMask S hH x.1 := by
  rw [mask_eq S hH x] at hf ⊢
  simp only [verify, S.correct _ _ hf]

theorem verify_valid (S : SortingRows n p w c) (hH : 0 < H) (hg : g ≤ 2^p)
    (hc : Requested d addr) (hs : Sized H j J d) (z : Fin n → Draws p H) (coins : S.Coins) :
    (verify S hH ((describe j J addr,z),coins)).1 = true ↔
      Fits (routeMask S hH (describe j J addr)) (routeBits S hH (describe j J addr,z)) coins ∧
      works j J addr z := by
  let x := (describe j J addr,z)
  have he : routeMask S hH (describe j J addr) = S.mask (packets hH x) := mask_eq S hH x
  rw [he, routeBits]
  have hv := S.valid (packets hH x) coins
  by_cases hf : Fits (S.mask (packets hH x)) (S.expected (packets hH x)) coins
  · have hb := sorted_checks hg hc hs (S.perm (packets hH x)) (S.ordered _)
    change accept ((S.run (packets hH x, coins)).2.1, testAll x,
      testLinks (S.run (packets hH x, coins)).1) = true ↔ _
    rw [S.correct _ _ hf]
    simp only [accept, true_and, Bool.and_eq_true, testLinks, decide_eq_true_eq, hb]
    have ha := all_iff j J addr z
    unfold x at *
    rw [ha]
    exact ⟨fun h => ⟨hf,h⟩, fun h => h.2⟩
  · have hn := mt hv.mp hf
    unfold x at *
    simp only [verify, accept, Bool.and_eq_true, hn, hf, Bool.false_eq_true, false_and]

end HexagonV2.Factorial
