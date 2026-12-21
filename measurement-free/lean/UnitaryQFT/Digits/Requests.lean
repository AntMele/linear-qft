import UnitaryQFT.Digits.Table

/-! Every request outside the short table charges at least one full threshold to the sum of degrees and digit positions. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


abbrev Requests (m p : ℕ) := Fin m → Cell p

def mark (r : ℕ) (x : Cell p) := !covers r r x
def load (x : Cell p) := x.2.1.val + x.2.2.2.val

theorem heavy {x : Cell p} (h : mark r x) : 2^r ≤ load x := by
  have hh : 2^r ≤ 2^(r+r) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold load
  by_cases hx : x.1 <;> simp [mark,covers,hx] at h <;> omega

theorem rare {z : Requests m p} (hz : ∑ i, load (z i) ≤ v) :
    (support (mark r ∘ z)).card ≤ v / 2^r := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = ∑ _ ∈ support (mark r ∘ z), 2^r := by simp
    _ ≤ ∑ i ∈ support (mark r ∘ z), load (z i) :=
      sum_le_sum fun _ hi => heavy (mem_filter.mp hi).2
    _ ≤ ∑ i, load (z i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ v := hz

def prepare (t : Data) (s w r : ℕ) (z : Requests m p) :
    Select.Tables m (3+(s+w)) (3+(r+r)) :=
  ((bitsFor (tableBit t p s w),mark r ∘ z,address s w ∘ z),
    bitsFor (tableBit t p r r),address r r ∘ z)

def target (t : Data) (s : ℕ) (x : Cell p) :=
  (!x.1 || decide (x.2.1.val < 2^s)) && intended t x

theorem mask (t : Data) (hw : t.rows.fractional ≤ 2^w) (hp : p = s+w) (x : Cell p) :
    (covers s w x && intended t x) = target t s x := by
  have hh := ZMod.val_lt x.2.2.2
  by_cases hx : x.1
  · by_cases hf : x.2.2.2.val < 2^w
    · simp [target,covers,hx,hf]
    · have hnil : ¬ x.2.2.2.val < t.rows.fractional := by omega
      simp [target,covers,hx,hf,intended,present,magnitude,hnil]
  · simp [target,covers,hx,←hp,hh]

def answers (c : Machine) (t : Data) (s w r k : ℕ) (z : Requests m p)
    (i : Fin m) :=
  covers s w (z i) && Select.hybrid c k (prepare t s w r z) i

theorem answer_ok (c : Machine) (t : Data) (hw : t.rows.fractional ≤ 2^w) (hp : p = s+w)
    (z : Requests m p) (hz : ∑ i, load (z i) ≤ v) (i : Fin m) :
    answers c t s w r (v/2^r) z i = target t s (z i) := by
  rw [answers,Select.hybrid_ok _ _ _ (rare hz),←mask t hw hp]
  simp only [prepare,Select.extract,Function.comp_apply,mark]
  cases hs : covers r r (z i)
  · simp only [Bool.not_false,ite_true]
    cases hf : covers s w (z i)
    · rfl
    · rw [table_ok t hf]
  · simp only [Bool.not_true,Bool.false_eq_true,if_false,table_ok t hs]

end Digits

end UnitaryQFT.Preprocessing.Wired
