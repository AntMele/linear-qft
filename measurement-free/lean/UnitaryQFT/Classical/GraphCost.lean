import UnitaryQFT.Classical.GraphCounts
import UnitaryQFT.Product.FixedTrial

/-! A recursive fork at depth i+1 uses graphs on span a i and half a i
vertices. We allow a fresh search on both sides, including the port
table, even if a previous level used the same graph or table. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product.Cyclic Finset

def checks (M p b r n : ℕ) [NeZero M] [NeZero p] :=
  graphTests p b n + tableTests M b r

def trials (M p b r a j : ℕ) [NeZero M] [NeZero p] :=
  ∑ i ∈ range j, (checks M p b r (span a i) + checks M p b r (half a i))

def coeff (b r : ℕ) := (2*D b+5)+(r*D b+3+(r+D b))

def scale (b r : ℕ) := 800*(coeff b r+3)

variable {M p n a j s k : ℕ} [NeZero M] [NeZero p]

theorem checks_le (hm : M ≤ 2^p) (hn : 0 < n) (hu : n ≤ span a j)
    (ht : span a j ≤ 2^p) (b r : ℕ) :
    checks M p b r n ≤ 2^(coeff b r*(span a j*p)+1) := by
  have hp := NeZero.pos p
  have hw : p ≤ span a j*p := Nat.le_mul_of_pos_left _ (hn.trans_le hu)
  rw [checks,pow_succ',two_mul]
  apply Nat.add_le_add
  · exact (graph_bound (hu.trans ht) (Nat.mul_pos hn hp) b).trans
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ hu)))
  · exact (table_bound hm b r).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_add_left _ _) hw))

theorem trials_le (hm : M ≤ 2^p) (ha : 0 < a) (ht : span a j ≤ 2^p)
    (b r : ℕ) : trials M p b r a j ≤ 2^((coeff b r+3)*(span a j*p)) := by
  let w := span a j*p
  have hp := NeZero.pos p
  have hw : 0 < w := by unfold w span half; positivity
  have hj : j ≤ 2^w := by
    have hu : 2^j ≤ half a j := Nat.le_mul_of_pos_left _ (by positivity)
    have hv : half a j ≤ span a j := Nat.le_mul_of_pos_left _ (by decide)
    have ht' : span a j ≤ w := Nat.le_mul_of_pos_right _ hp
    exact Nat.lt_two_pow_self.le.trans
      (hu.trans (hv.trans (ht'.trans Nat.lt_two_pow_self.le)))
  calc
    _ ≤ ∑ _i ∈ range j, 2^(coeff b r*w+2) := by
      apply sum_le_sum
      intro i hi
      have h : span a i ≤ span a j := by
        unfold span half
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le))
      have h' : half a i ≤ span a i := Nat.le_mul_of_pos_left _ (by decide)
      rw [pow_succ',two_mul]
      exact Nat.add_le_add
        (checks_le hm (by unfold span half; positivity) h ht b r)
        (checks_le hm (by unfold half; positivity) (h'.trans h) ht b r)
    _ = j * 2^(coeff b r*w+2) := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ 2^w * 2^(coeff b r*w+2) := Nat.mul_le_mul_right _ hj
    _ ≤ 2^((coeff b r+3)*w) := by
      rw [←pow_add,add_mul (coeff b r)]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bound_seed (hk : 0 < k) (hm : M+1 = 2^p) (ha : 0 < a)
    (ht : 4*columns (span a j) (Fixed.Coord k) ≤ 2^p)
    (hr : Fixed.bits p a j (Fixed.Coord k) < 800*s) :
    trials M p (2^k) ((2*k)^10) a j ≤ 2^(scale (2^k) ((2*k)^10)*s) := by
  have hc : 0 < Fintype.card (Fixed.Coord k) := by rw [Fintype.card_fin]; positivity
  have hn : span a j ≤ 2^p := by
    unfold columns at ht
    have := Nat.le_mul_of_pos_right (3*span a j) hc
    omega
  rw [Fixed.bits_eq] at hr
  have hw := (Nat.le_mul_of_pos_left (span a j*p)
    (show 0 < 4*Fintype.card (Fixed.Coord k) by positivity)).trans hr.le
  apply (trials_le (show M ≤ 2^p by omega) ha hn _ _).trans
  rw [scale,mul_comm 800, mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hw)

end UnitaryQFT.Preprocessing.Graph
