import UnitaryQFT.Classical.Simulation

/-! Classical table updates in Appendix D. A table contains the actual
amplitudes of the local circuit. The computation never evaluates the
roots of unity that appear in the proof. A unit of work is an address
addition, a table read, a complex arithmetic operation or a conjugation.
Summing a list charges one addition per term, starting at zero. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Table
open LinearQFT Finset
open scoped ComplexConjugate

abbrev Data (s : ℕ) := Word s → Word s → ℂ

structure Counted where
  val : ℂ
  work : ℕ

namespace Counted

def read (z : ℂ) : Counted := ⟨z,1⟩
def reflect (z : Counted) : Counted := ⟨conj z.val, z.work+1⟩
def times (a b : Counted) : Counted := ⟨a.val*b.val,a.work+b.work+1⟩

def average {s : ℕ} (f : Word s → Counted) : Counted :=
  ⟨(∑ t, (f t).val) / (2:ℂ)^s, (∑ t, ((f t).work+1))+1⟩

/-- The cubic uses the stored value three times after a single evaluation. -/
def amplify (z : Counted) : Counted :=
  ⟨z.val * (3-z.val*conj z.val) / 2, z.work+5⟩

end Counted

variable {s : ℕ}

def update (A : Data s) (x y : Word s) : Counted :=
  Counted.amplify (Counted.average fun t =>
    let z := Counted.times (Counted.read (A (x+t) y))
      (Counted.reflect (Counted.read (A t y)))
    { z with work := z.work+1 })

def iterate (A : Data s) : ℕ → Data s × ℕ
  | 0 => (A,0)
  | j+1 =>
    let prev := iterate A j
    let B := update prev.1
    (fun x y => (B x y).val, prev.2 + ∑ x, ∑ y, (B x y).work)

def phased (f : Data s) : Data s := fun x y => χ (x*y) * f x y

def improve (f : Data s) : Data s := fun x y =>
  let z := (∑ t, f (x+t) y * conj (f t y)) / (2:ℂ)^s
  z * (3-z*conj z) / 2

theorem update_correct (f : Data s) (x y : Word s) :
    (update (phased f) x y).val = phased (improve f) x y := by
  let a := χ (x*y)
  have hc : a * conj a = 1 := by unfold a; rw [←χ_sub, sub_self, χ_zero]
  have factor (t : Word s) :
      phased f (x+t) y * conj (phased f t y) = a * (f (x+t) y * conj (f t y)) := by
    have hu : χ (t*y) * conj (χ (t*y)) = 1 := by rw [←χ_sub, sub_self, χ_zero]
    rw [phased, phased, add_mul, χ_add, map_mul]
    unfold a
    linear_combination χ (x*y) * f (x+t) y * conj (f t y) * hu
  let z := (∑ t, f (x+t) y * conj (f t y)) / (2:ℂ)^s
  have he : (∑ t, phased f (x+t) y * conj (phased f t y)) / (2:ℂ)^s = a*z := by
    simp only [factor, ←mul_sum, mul_div_assoc, z]
  simp only [update, Counted.amplify, Counted.average, Counted.times, Counted.reflect, Counted.read,
    he]
  change a*z*(3-a*z*conj (a*z))/2 = a*(z*(3-z*conj z)/2)
  rw [map_mul, mul_mul_mul_comm a z, hc, one_mul]
  ring

theorem iterate_correct (f : Data s) (j : ℕ) :
    (iterate (phased f) j).1 = phased (improve^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate, Function.iterate_succ_apply', ih]
    exact funext fun x => funext fun y => update_correct _ x y

theorem update_work (A : Data s) (x y : Word s) :
    (update A x y).work = 6*2^s + 6 := by
  simp [update, Counted.amplify, Counted.average, Counted.times, Counted.reflect, Counted.read,
    Word, ZMod.card]
  ring

theorem iterate_work (A : Data s) (j : ℕ) :
    (iterate A j).2 = j * ((2^s)^2 * (6*2^s + 6)) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    simp only [iterate, ih, update_work, sum_const, card_univ, smul_eq_mul, Word, ZMod.card]
    ring

/-- Even charging an arbitrary fixed polynomial in the bit length per
operation, a fixed number of updates costs at most a constant times P. -/
theorem iterate_budget (C d j : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, 2*divisor C ≤ p+1 → ∀ A : Data (subword C p),
      (iterate A j).2 * (p+1)^d ≤ B*2^p := by
  obtain ⟨b,hb⟩ := table_updates C d
  refine ⟨j*12*b,fun p hp A => ?_⟩
  let Q := tableSide C p
  have hQ : 0 < Q := by unfold Q tableSide; positivity
  rw [iterate_work]
  calc
    _ ≤ j * (Q^2 * (12*Q)) * (p+1)^d := by
      change j * (Q^2 * (6*Q+6)) * (p+1)^d ≤ _
      gcongr; omega
    _ = j*12*(Q^3*(p+1)^d) := by ring
    _ ≤ _ := by rw [mul_assoc (j*12) b]; exact Nat.mul_le_mul_left _ (hb p hp)

end UnitaryQFT.Preprocessing.Table
