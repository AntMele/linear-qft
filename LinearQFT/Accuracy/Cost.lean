import LinearQFT.Accuracy.Scale

/-! Simultaneous estimates, including a possibly incomplete final batch. -/

noncomputable section
namespace LinearQFT.AccuracyBounds
open Factory Blocks Circuit Scaling

variable {l p n Q L m : ℕ} {ε : ℝ}

theorem factory_bound (w d : ℕ) :
    factoryGates w d Q m p ≤ (costFactor w d+6)*(Q*p+m*p^2) := by
  have he : (Q+m)*p ≤ Q*p+m*p^2 := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left m
      (Nat.le_self_pow (by decide : 2 ≠ 0) p)) _
  rw [factoryGates,add_mul _ _ (Q*p+m*p^2)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ he)
    (by nlinarith [Nat.zero_le (Q*p)])

def gateConstant (S : Setup) :=
  (costFactor S.band S.family.d+6) * (6 + batchFactor S 0*16^2) + 3

def spaceConstant (S : Setup) := 3 * (batchFactor S 0)*16 + 3*16

theorem charges (S : Setup) (hQ : Q*p ≤ 6*n)
    (hs : p ≤ 16*l) (hm : m ≤ batchFactor S 0*l) :
    factoryGates S.band S.family.d Q m p + 3*n ≤ gateConstant S*(n+l^3) ∧
    peak m p ≤ spaceConstant S*l^2 := by
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) l
  have hmp := Nat.mul_le_mul hm hs
  have hmp' := Nat.mul_le_mul hm (Nat.pow_le_pow_left hs 2)
  constructor
  · have hh : Q*p + m*p^2 ≤ (6 + batchFactor S 0 * 16^2) * (n+l^3) := by
      refine (Nat.add_le_add hQ hmp').trans ?_
      rw [add_mul]
      exact Nat.add_le_add (by omega)
        (by nlinarith [Nat.zero_le (batchFactor S 0*n)])
    rw [gateConstant,add_mul,mul_assoc]
    exact Nat.add_le_add ((factory_bound _ _).trans (Nat.mul_le_mul_left _ hh)) (by omega)
  · rw [peak,spaceConstant,add_mul]
    exact Nat.add_le_add (by nlinarith) (by nlinarith)

theorem sizes (S : Setup) (hn : 0 < n) (hε : 0 < ε) (hl : 0 < l)
    (h : n/ε ≤ (2:ℝ)^l) (s : Layout (Blocks.width n (ε/8)) n L) :
    let b := Blocks.width n (ε/8)
    operations S n b L ε ≤ gateConstant S*(n+l^3) ∧
    workspace S b L ε ≤ spaceConstant S*l^2 := by
  let b := Blocks.width n (ε/8)
  have he := resources s (width_le n _)
  have hb : 0 < b := s.dimensions.2.2.1
  have hu : 4*(↑(2*b : ℕ):ℝ)*((copies L:ℝ)+1)/(ε/4) ≤ (2:ℝ)^(8*l) := by
    have hc : (↑(2*b : ℕ):ℝ)*((copies L:ℝ)+1) ≤ 8*n := by exact_mod_cast he.2.2
    refine le_trans ?_ (margin _ h hl)
    rw [div_div_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hε.le
  have hp := Nat.mul_pos (by decide : 0 < 2) hb
  have hm := batch_scale S hp (by positivity : 0 < ε/4) hl hu
  have ht : b ≤ 8*l := width_scale hn hε h hl
  exact charges S he.2.1 (by unfold b at *; omega) hm

end LinearQFT.AccuracyBounds
