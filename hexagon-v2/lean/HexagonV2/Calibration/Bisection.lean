import HexagonV2.Calibration.Threshold
import UnitaryQFT.Classical.ScalarSeed
import UnitaryQFT.Classical.RadPhase

/-!
# Binary search with exact signs in the real quadratic tower

A transcript records all comparison arguments. Both the direct cutoff and
a dyadic approximation use p+1 comparisons at precision p. The extra bit
allows either endpoint to be attained.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

variable {p n m l v : ℕ}

structure Search where
  answer : ℕ
  queries : List ℕ
  deriving Repr

def search (test : ℕ → Bool) : ℕ → ℕ → Search
  | 0, l => ⟨l,[]⟩
  | m+1, l =>
    let k := l+2^m
    let r := search test m (if test k then k else l)
    ⟨r.answer,k :: r.queries⟩

theorem search_size (test : ℕ → Bool) (m l : ℕ) :
    (search test m l).queries.length = m ∧
    ∀ k ∈ (search test m l).queries, l ≤ k ∧ k < l+2^m := by
  induction m generalizing l with
  | zero => simp [search]
  | succ m ih =>
    let k := l+2^m
    have hh := ih (if test k then k else l)
    refine ⟨by simp only [search,List.length_cons,hh.1,k],?_⟩
    intro j hj
    rw [search,List.mem_cons] at hj
    rw [pow_succ]
    have h : 0 < 2^m := by positivity
    rcases hj with hj|hj
    · omega
    · have h' := hh.2 j hj
      unfold k at h'
      split at h' <;> omega

theorem search_correct {test : ℕ → Bool} (ht : ∀ k, test k = true ↔ k ≤ v)
    (hl : l ≤ v) (hu : v < l + 2^m) : (search test m l).answer = v := by
  induction m generalizing l with
  | zero => simp [search]; omega
  | succ m ih =>
    rw [pow_succ] at hu
    simp only [search,ht]
    split <;> apply ih <;> omega

/-- Compare k to x/y by clearing the positive denominator. -/
def ratioTest (x y : Rad n) (k : ℕ) : Bool := (x - Rad.rat k * y).nonneg

theorem ratioTest_iff {x y : Rad n} (hx : 0 ≤ x.val) (hy : 0 < y.val) (k : ℕ) :
    ratioTest x y k = true ↔ k ≤ ⌊x.val/y.val⌋₊ := by
  simp [ratioTest,Rad.nonneg_iff,Rad.val_rat,sub_nonneg,
    Nat.le_floor_iff (div_nonneg hx hy.le), le_div_iff₀ hy]

def ratio (p : ℕ) (x y : Rad n) : Search := search (ratioTest x y) (p+1) 0

theorem ratio_size (p : ℕ) (x y : Rad n) :
    (ratio p x y).queries.length = p+1 ∧
    ∀ k ∈ (ratio p x y).queries, k < 2^(p+1) := by
  simpa [ratio] using search_size (ratioTest x y) (p+1) 0

theorem ratio_eq (p : ℕ) {x y : Rad n}
    (hx : 0 ≤ x.val) (hy : 0 < y.val) (h : x.val/y.val ≤ 2^p) :
    (ratio p x y).answer = ⌊x.val/y.val⌋₊ := by
  apply search_correct (ratioTest_iff hx hy) (Nat.zero_le _)
  rw [zero_add,Nat.floor_lt (div_nonneg hx hy.le)]
  push_cast
  exact h.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- This executable integer agrees with the exact real floor used in the
physical proof. The sign test accepts equality. -/
def cutoff (p : ℕ) (z : Rad n) : ℕ :=
  (ratio p (Rad.rat (2^p)) (Rad.rat 2 * z)).answer

theorem cutoff_eq (p : ℕ) {z : Rad n} (hz : z.val ∈ Set.Icc (1/2:ℝ) 1) :
    cutoff p z = acceptance p z.val := by
  have hn : 1 ≤ 2*z.val := by linarith [hz.1]
  have hy : 0 < (Rad.rat 2 * z).val := by simp [Rad.val_rat]; linarith
  have hx : 0 ≤ (Rad.rat (n:=n) (2^p)).val := by simp [Rad.val_rat]
  have h : (Rad.rat (n:=n) (2^p)).val / (Rad.rat 2 * z).val ≤ 2^p := by
    simpa [Rad.val_rat] using div_le_self (by positivity : 0 ≤ (2:ℝ)^p) hn
  simp [cutoff,ratio_eq p hx hy h,Rad.val_rat,acceptance]

def estimate (p : ℕ) (z : Rad n) : ℚ :=
  (ratio p (Rad.rat (2^p) * z) (Rad.rat 1)).answer / (2:ℚ)^p

theorem estimate_eq (p : ℕ) {z : Rad n} (hz : z.val ∈ Set.Icc (0:ℝ) 1) :
    (estimate p z:ℝ) = ⌊(2:ℝ)^p*z.val⌋₊ / (2:ℝ)^p := by
  have hy : 0 < (Rad.rat (n:=n) 1).val := by simp [Rad.val_rat]
  have hx : 0 ≤ (Rad.rat (2^p) * z).val := by
    simpa [Rad.val_rat] using mul_nonneg (by positivity : 0 ≤ (2:ℝ)^p) hz.1
  have h : (Rad.rat (2^p) * z).val / (Rad.rat (n:=n) 1).val ≤ 2^p := by
    simpa [Rad.val_rat] using mul_le_of_le_one_right (by positivity : 0 ≤ (2:ℝ)^p) hz.2
  simp [estimate,ratio_eq p hx hy h,Rad.val_rat]

theorem estimate_error (p : ℕ) {z : Rad n} (hz : z.val ∈ Set.Icc (0:ℝ) 1) :
    |(estimate p z:ℝ)-z.val| ≤ 1/(2:ℝ)^p := by
  rw [estimate_eq p hz,abs_le]
  have h := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^p) hz.1)
  have h' := Nat.lt_floor_add_one ((2:ℝ)^p*z.val)
  constructor <;> field_simp <;> linarith

theorem estimate_valid (p : ℕ) {z : Rad n} (hz : z.val ∈ Set.Icc (1/2:ℝ) 1) :
    Valid p (threshold p (estimate (p+2) z)) z.val :=
  threshold_valid hz (estimate_error _ ⟨by linarith [hz.1],hz.2⟩)

end HexagonV2.Calibration
