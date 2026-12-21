import UnitaryQFT.Calibration.Bisect

/-! Division for the three cumulative probabilities. The computed
coefficients of the scaled overlap can be longer than the precision
of the phase selector, so the division cost uses the former width. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Small
open Exact.Run

/-- Only the m+1 possible quotient bits need to be tested. The
operands in each comparison are charged at the full precision. -/
def index (b m : ℕ) (x y : ℤ) :=
  search b (fun j => decide (j*y.toNat ≤ (2^m*x).toNat)) (m+1) 0

def ratio (b m : ℕ) (x y d : ℤ) : Charged Cuts :=
  let A := index b m (d-|y|+x) (2*d)
  let B := index b m (d-|y|) d
  let C := index b m (2*d-|y|+y) (2*d)
  ⟨⟨A.out,B.out,C.out⟩,A.cost+B.cost+C.cost+8*trial b⟩

theorem index_eq {b : ℕ} (_hm : m < b) {x y : ℤ} (hy : 0 < y)
    (h : Cuts.index m x y ≤ 2^m) : (index b m x y).out = Cuts.index m x y := by
  refine search_correct b ?_ (Nat.zero_le _) ?_
  · intro j
    rw [decide_eq_true_eq,Cuts.index,Nat.le_div_iff_mul_le (by omega)]
  · rw [zero_add]
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem ratio_eq {b : ℕ} (hm : m < b) {x y d : ℤ} (hd : 0 < d)
    (h : (Cuts.fromFraction m x y d).Valid m) :
    (ratio b m x y d).out = Cuts.fromFraction m x y d := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [Cuts.fromFraction] at ha hb hc
  simp only [ratio,Cuts.fromFraction]
  rw [index_eq hm (by omega : 0 < 2*d) (ha.trans (hb.trans hc)),
    index_eq hm hd (hb.trans hc),index_eq hm (by omega : 0 < 2*d) hc]

def registers (b : ℕ) := 4*b+8

def cuts (b : ℕ) (z : Gaussian) (d m : ℕ) : Charged Cuts :=
  let w := registers b
  let r := ratio w m (z.re*2^d) (-z.im*2^d) (2*z.normSq)
  ⟨r.out,r.cost+6*trial w⟩

theorem cuts_eq {b : ℕ} {z : Gaussian} (hm : m ≤ b) (hz : z.val d ≠ 0)
    (h : (Cuts.compute z d m).Valid m) :
    (cuts b z d m).out = Cuts.compute z d m := by
  simp only [cuts,Cuts.compute]
  exact ratio_eq (by unfold registers; omega : m < registers b) (Cuts.norm_pos hz) h

theorem cuts_cost (b : ℕ) (z : Gaussian) (d m : ℕ) (hm : m ≤ b) :
    (cuts b z d m).cost ≤ 10240*(registers b)^3 := by
  have ht := trial_bound (registers b) (by unfold registers; omega)
  simp only [cuts,ratio,index,search_cost]
  calc
    _ = (3*(m+1)+14)*trial (registers b) := by ring
    _ ≤ 20*registers b*(512*(registers b)^2) := Nat.mul_le_mul (by unfold registers; omega) ht
    _ = _ := by ring

/-- All three scaled numerators fit, including a sign bit. The
quotient search uses a product of two registers for its trial. -/
theorem operands {b : ℕ} {z : Gaussian} (h : z.Fits b) (hd : d ≤ b) (hm : m ≤ b) :
    let x := z.re*2^d
    let y := -z.im*2^d
    let e := 2*z.normSq
    let N := (2:ℤ)^m
    0 ≤ e ∧ 2*e ≤ 2^(registers b-2) ∧
    |N*(e-|y|+x)| ≤ 2^(registers b-2) ∧ |N*(e-|y|)| ≤ 2^(registers b-2) ∧
    |N*(2*e-|y|+y)| ≤ 2^(registers b-2) := by
  intro x y e N
  let r := (2:ℤ)^b
  have hr : 1 ≤ r := one_le_pow₀ (by decide)
  have he : 0 ≤ e := by unfold e Gaussian.normSq; nlinarith
  have he' : e ≤ 4*r^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) h.1 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) h.2 2
    rw [sq_abs] at hu hv
    unfold r e Gaussian.normSq
    nlinarith
  have hs : (2:ℤ)^d ≤ r := pow_le_pow_right₀ (by decide) hd
  have hx : |x| ≤ r^2 := by
    unfold x
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^d),sq]
    exact mul_le_mul h.1 hs (by positivity) (by positivity)
  have hy : |y| ≤ r^2 := by
    unfold y
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^d),sq]
    exact mul_le_mul h.2 hs (by positivity) (by positivity)
  have hN : |N| ≤ r := by
    rw [abs_of_nonneg (by unfold N; positivity)]
    exact pow_le_pow_right₀ (by decide) hm
  have ht : r * (16*r^2) ≤ 2^(registers b-2) := by
    rw [show r*(16*r^2) = 2^(4+b*3) by unfold r; rw [pow_add,pow_mul]; ring]
    exact pow_le_pow_right₀ (by decide) (by unfold registers; omega)
  have haux (q : ℤ) (hq : |q| ≤ 16*r^2) : |N*q| ≤ 2^(registers b-2) := by
    rw [abs_mul]
    exact (mul_le_mul hN hq (abs_nonneg _) (by omega)).trans ht
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  refine ⟨he,le_trans ?_ ht,haux _ ?_,haux _ ?_,haux _ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg r)]
  all_goals rw [abs_le]; constructor <;> linarith [abs_nonneg y]

end Small
end UnitaryQFT.Preprocessing.Calibration
