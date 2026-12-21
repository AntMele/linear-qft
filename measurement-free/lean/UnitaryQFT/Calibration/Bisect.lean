import UnitaryQFT.Calibration.Scalar

/-! Digit by digit integer square root and division. These versions
are for the small table calculation, where a schoolbook product is
enough. We charge every tested bit including the rejected ones. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Small
open Exact.Run

/-- One step reads two operands, forms a trial value, multiplies,
compares and selects the next lower endpoint. -/
def trial (b : ℕ) := Fee.mul b + 8*Fee.read b + 12*Fee.plus b

theorem trial_bound (b : ℕ) (hb : 1 ≤ b) : trial b ≤ 512*b^2 := by
  unfold trial Fee.mul Fee.read Fee.plus
  nlinarith

def descend (b : ℕ) (p : ℕ → Bool) : ℕ → ℕ → ℕ → Charged ℕ
  | 0,lo,c => ⟨lo,c⟩
  | k+1,lo,c =>
    let x := lo + 2^k
    descend b p k (if p x then x else lo) (c+trial b)

def search (b : ℕ) (p : ℕ → Bool) (k lo : ℕ) := descend b p k lo 0

theorem search_cost (b : ℕ) (p : ℕ → Bool) (k lo : ℕ) :
    (search b p k lo).cost = k*trial b := by
  suffices ∀ c, (descend b p k lo c).cost = c+k*trial b by
    simpa [search] using this 0
  induction k generalizing lo with
  | zero => simp [descend]
  | succ k ih =>
    intro c
    rw [descend,ih,Nat.succ_mul]
    omega

theorem search_correct (b : ℕ) {p : ℕ → Bool} {v lo : ℕ}
    (h : ∀ i, p i = true ↔ i ≤ v) (hl : lo ≤ v) (hu : v < lo+2^k) :
    (search b p k lo).out = v := by
  suffices ∀ c, (descend b p k lo c).out = v from this 0
  induction k generalizing lo with
  | zero => intro c; simp only [descend]; rw [pow_zero] at hu; omega
  | succ k ih =>
    intro c
    rw [pow_succ] at hu
    simp only [descend,h]
    split <;> exact ih (by omega) (by omega) _

def sqrt (b x : ℕ) : Charged ℕ := search b (fun j => decide (j*j ≤ x)) b 0

def div (b x y : ℕ) : Charged ℕ := search b (fun j => decide (j*y ≤ x)) b 0

theorem sqrt_eq {b x : ℕ} (h : x.sqrt < 2^b) : (sqrt b x).out = x.sqrt := by
  apply search_correct b _ (Nat.zero_le _) (by simpa only [zero_add] using h)
  intro j
  simp only [decide_eq_true_eq,Nat.le_sqrt]

theorem div_eq {b x y : ℕ} (hy : 0 < y) (h : x/y < 2^b) :
    (div b x y).out = x/y := by
  apply search_correct b _ (Nat.zero_le _) (by simpa only [zero_add] using h)
  intro j
  simp only [decide_eq_true_eq,Nat.le_div_iff_mul_le hy]

def coordinate (k : ℕ) : ℕ → Charged ℕ
  | 0 => ⟨0,0⟩
  | i+1 =>
    let D := 2^k
    let z := coordinate k i
    let r := sqrt (k+3) (2*D*D+D*z.out)
    ⟨r.out,z.cost+r.cost+trial (k+3)⟩

theorem coordinate_eq (k n : ℕ) : (coordinate k n).out = Root.cosine (2^k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coordinate,ih]
    apply sqrt_eq
    apply lt_of_le_of_lt (Root.cosine_le (2^k) (n+1))
    rw [pow_add]
    have : 0 < 2^k := by positivity
    omega

theorem coordinate_cost (k n : ℕ) :
    (coordinate k n).cost = n*((k+3)*trial (k+3) + trial (k+3)) := by
  induction n with
  | zero => simp [coordinate]
  | succ n ih => simp only [coordinate,ih,sqrt,search_cost,Nat.succ_mul,add_assoc]

def root (s t : ℕ) : Charged Gaussian :=
  let k := Root.bits s t
  let c := coordinate k (s-2)
  let y := sqrt (k+3) ((2*2^k)^2 - c.out^2)
  ⟨⟨c.out,y.out⟩, c.cost + y.cost + trial (k+3)⟩

theorem root_eq (s t : ℕ) : (root s t).out = Root.approximate s t := by
  simp only [root,coordinate_eq,Root.approximate]
  congr 2
  apply sqrt_eq
  apply lt_of_le_of_lt (Root.sine_le _ _)
  rw [pow_add]
  have : 0 < 2^Root.bits s t := by positivity
  omega

theorem root_bound (s t : ℕ) :
    (root s t).cost ≤ (s+1)*(Root.bits s t+4)*(512*(Root.bits s t+4)^2) := by
  let k := Root.bits s t
  have ht := trial_bound (k+3) (by omega)
  simp only [root,coordinate_cost,sqrt,search_cost]
  calc
    _ = (s-2+1)*(k+4)*trial (k+3) := by unfold k; ring
    _ ≤ _ := by
      change _ ≤ (s+1)*(k+4)*(512*(k+4)^2)
      apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Small
end UnitaryQFT.Preprocessing.Calibration
