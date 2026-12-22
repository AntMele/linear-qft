import HexagonV2.Lookup.Assignment

/-!
# Identifying the multiplicities

The proposed counts use a sparse table of nonzero values. Requiring
the support flags to agree with the counts fixes their description,
and checking the total certifies the input bound for replication.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- The extra high bit allows all requests to target a single block. -/
abbrev Sizes (q : ℕ) := Transport.Counts (2^q) (q+1)
abbrev Frequencies (q : ℕ) := Table (Word (q+1)) (2^q)

def amounts (x : Table (Word p) n) : Transport.Counts n p := fun i => (x i).2

def identify (v : Transport.Counts n p) : Table (Word p) n :=
  fun i => (decide (v i ≠ 0),v i)

def sizes (x : Requests q A n) : Sizes q := fun i => tally x i

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem sizes_val {x : Requests q A n} (h : population x ≤ 2^q) (i : Fin (2^q)) :
    (sizes x i).val = tally x i := by
  have hh : tally x i ≤ population x := by
    rw [← tally_sum]
    exact single_le_sum (f:=tally x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he : tally x i < 2^(q+1) := by
    have : 0 < 2^q := by positivity
    rw [pow_succ]
    omega
  exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt he)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem sizes_total {x : Requests q A n} (h : population x ≤ 2^q) :
    Transport.total (sizes x) = population x := by
  simp only [Transport.total,sizes_val h,tally_sum]

@[simp] theorem amounts_identify (v : Transport.Counts n p) : amounts (identify v) = v := rfl

theorem identify_clean (v : Transport.Counts n p) : Canonical (identify v) := by
  intro i
  simp [identify]

theorem identify_count (v : Transport.Counts n p) : population (identify v) ≤ Transport.total v := by
  apply sum_le_sum
  intro i _
  simp only [identify,decide_eq_true_eq]
  split
  · have hh : (v i).val ≠ 0 := by
      intro he
      apply ‹v i ≠ 0›
      exact (ZMod.val_injective _) (he.trans ZMod.val_zero.symm)
    omega
  · exact Nat.zero_le _

theorem identify_busy (v : Transport.Counts n p) :
    busy (identify v) = true ↔ 0 < Transport.total v := by
  rw [busy_eq]
  have h (x : Word p) : x.val = 0 ↔ x = 0 :=
    ⟨fun h => (ZMod.val_injective _) (h.trans ZMod.val_zero.symm),by rintro rfl; simp⟩
  simp [identify,Transport.total,← Nat.ne_zero_iff_zero_lt,h]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem sizes_busy {x : Requests q A n} (h : population x ≤ 2^q) :
    busy (identify (sizes x)) = busy x := by
  apply Bool.eq_iff_iff.mpr
  rw [identify_busy,sizes_total h,population_pos]

def countOK (y : Frequencies q) : Bool :=
  decide (identify (amounts y) = y) && decide (Transport.total (amounts y) ≤ 2^q)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem countOK_true {x : Requests q A n} (h : population x ≤ 2^q) :
    countOK (identify (sizes x)) = true := by
  simp [countOK,sizes_total h,h]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem sizes_unique {x : Requests q A n} (y : Frequencies q)
    (hy : countOK y = true) (h : (fun i => (amounts y i).val) = tally x) :
    y = identify (sizes x) := by
  have he : amounts y = sizes x := by
    funext i
    change amounts y i = (tally x i : Word (q+1))
    rw [← congrFun h i,ZMod.natCast_zmod_val]
  simp only [countOK,Bool.and_eq_true,decide_eq_true_eq] at hy
  have hv := hy.1
  exact hv.symm.trans (congrArg identify he)

theorem sizes_small {y : Frequencies q} (hy : countOK y = true) :
    Transport.total (amounts y) ≤ 2^q := by
  simp only [countOK,Bool.and_eq_true,decide_eq_true_eq] at hy
  exact hy.2

end HexagonV2.Lookup
