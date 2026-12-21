import UnitaryQFT.Classical.DyadicSize

/-! Schoolbook bit costs for exact integer updates. The width is fixed
before tabulation so that all entries have the same size, including zero.
The arithmetic below uses signed integer additions, shifts and products,
with indexed memory charged for both the address and the data. -/
namespace UnitaryQFT.Preprocessing.Exact
open scoped ComplexConjugate
open LinearQFT

namespace Fee
/-- Charge a signed ripple addition including sign and magnitude handling. -/
def plus (n : ℕ) := 32*n
/-- For each bit, form one shifted row and add it to the double-width accumulator. -/
def mul (n : ℕ) := n * (2*n + plus (2*n)) + 2*n
def read (n : ℕ) := 2*n + 4*n
def add (n : ℕ) := 4 * plus n
def reflect (n : ℕ) := 4*n
def times (n : ℕ) := 16 * mul n + 12 * plus (2*n)
def scale (n : ℕ) := 4*n
/-- Divide by a power of two by incrementing the denominator exponent. -/
def divide (n : ℕ) := plus n

/-- Each summand uses an index addition, two reads, conjugation,
multiplication and accumulation. Charge also the loop counter. -/
def summand (n : ℕ) := plus n + 2*read n + reflect n + times n + add n + plus n

/-- Average then apply the cubic. We include the shifts needed for 3
and for denominator alignment, the final write, and the index arithmetic.
We charge for four full traversals because Coeff.total sums each of the
four coordinates separately. -/
def entry (s n : ℕ) :=
  4 * (2^s * summand n) + divide n +
  2*times n + 2*reflect n + scale n + add n + divide n + read n + 10*plus n

theorem entry_le (s n : ℕ) (hn : 1 ≤ n) : entry s n ≤ 20000 * 2^s * n^2 := by
  have hh : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  unfold entry summand divide times reflect scale read add mul plus
  nlinarith [Nat.mul_le_mul_right (n^2) hh, Nat.mul_le_mul_right n hh,
    Nat.mul_le_mul_left (2^s) (show n ≤ n^2 by nlinarith)]

end Fee

/-- Include the initial cache as well as all j newly computed tables. -/
def work (s b j : ℕ) : ℕ :=
  let n := 32^j*b+2
  (2^s)^2 * (2*Fee.read n + 2*Fee.plus n + j*Fee.entry s n)

theorem work_le (s b j : ℕ) :
    work s b j ≤ 20000*(j+1)*(2^s)^3*(32^j*b+2)^2 := by
  let n := 32^j*b+2
  have hn : 1 ≤ n := by unfold n; omega
  have hr : 2*Fee.read n + 2*Fee.plus n ≤ 20000*2^s*n^2 := by
    have hh : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
    unfold Fee.read Fee.plus
    nlinarith [Nat.mul_le_mul_right (n^2) hh]
  refine (Nat.mul_le_mul_left ((2^s)^2)
    (Nat.add_le_add hr (Nat.mul_le_mul_left j (Fee.entry_le s n hn)))).trans_eq ?_
  unfold n
  ring

theorem budget (C w j : ℕ) :
    ∃ K : ℕ, ∀ p : ℕ, 2*divisor C ≤ p+1 →
      work (subword C p) (w*(p+1)+p+1) j ≤ K*2^p := by
  obtain ⟨k,hk⟩ := table_updates C 2
  let u := 32^j*(w+1)+2
  refine ⟨20000*(j+1)*u^2*k,fun p hp => ?_⟩
  have hh : 32^j * (w*(p+1)+p+1)+2 ≤ u*(p+1) := by unfold u; nlinarith
  calc
    _ ≤ _ := work_le _ _ _
    _ ≤ 20000*(j+1)*(2^subword C p)^3*(u*(p+1))^2 := by gcongr
    _ = 20000*(j+1)*u^2 * (tableSide C p ^ 3 * (p+1)^2) := by unfold tableSide; ring
    _ ≤ _ := by rw [mul_assoc (20000*(j+1)*u^2) k]; exact Nat.mul_le_mul_left _ (hk p hp)

/-- Starting from an exact, polynomial-bit seed circuit table, the
integer algorithm performs all subsequent refinements in linear total
bit work. The character is used only in the specification. -/
theorem short_tables (C a w : ℕ) :
    ∃ j K : ℕ, ∀ p B d : ℕ, 16*divisor C ≤ p+1 → B ≤ a*(p+1) → d ≤ w*(p+1) →
      ∀ A : Data (subword C p), (∀ x y, (A x y).Small (w*(p+1))) →
        (∀ x y, ‖value A d x y - χ (x*y)‖ ≤ 1/(2:ℝ)^subword C p) →
        work (subword C p) (w*(p+1)+p+1) j ≤ K*2^p ∧
        Fits (iterate A d j).1 (iterate A d j).2 (32^j*(w*(p+1)+p+1)) ∧
        ∀ x y, ‖value (iterate A d j).1 (iterate A d j).2 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B) := by
  obtain ⟨j,_,hj⟩ := Table.short_tables C a 2
  obtain ⟨K,hK⟩ := budget C w j
  refine ⟨j,K,fun p B d hp hB hd A hA he => ⟨hK p (by omega),?_,?_⟩⟩
  · have hs : subword C p ≤ p+1 :=
      (Nat.le_mul_of_pos_left _ (divisor_pos C)).trans (subword_bounds (by omega)).2.1
    exact Fits.iteration (d := d) ⟨by omega,by omega,by omega,
      fun x y => (hA x y).mono (by omega)⟩ j
  · let f : Table.Data (subword C p) := fun x y => conj (χ (x*y)) * value A d x y
    have hf : Table.phased f = value A d := by
      funext x y
      simp only [Table.phased,f,←mul_assoc,←χ_sub,sub_self,χ_zero,one_mul]
    have hb (x y) : ‖f x y - 1‖ ≤ 1/(2:ℝ)^subword C p := by
      have hh := he x y
      rw [←hf, Table.phased, ←mul_sub_one, norm_mul, norm_χ, one_mul] at hh
      exact hh
    rw [iterate_correct,←hf]
    exact (hj p B hp hB f hb).2

end UnitaryQFT.Preprocessing.Exact
