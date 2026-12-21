import UnitaryQFT.Product.TicketDraw
import UnitaryQFT.Encoding.CompareLeading

/-! A single register supplies the remaining dyadic probability. If
the exponent exceeds the register length, rejecting changes that
probability by at most the reciprocal of the register dimension. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Encoding
variable {s d L : ℕ}

def lowDraw (d : ℕ) (x : Word L) := d ≤ L ∧ x.val < 2^(L-d)

theorem lowDraw_error (d L : ℕ) :
    |sampleMean (lowDraw (L:=L) d) - 1/(2:ℝ)^d| ≤ 1/(2:ℝ)^L := by
  by_cases hd : d ≤ L
  · have hh : (∑ x : Word L, hit (lowDraw d x)) = (2:ℝ)^(L-d) := by
      rw [← Equiv.sum_comp (ZMod.finEquiv (2^L)).toEquiv]
      have he (n : ℕ) [NeZero n] (z : Fin n) : ((ZMod.finEquiv n).toEquiv z).val = z.val := by
        cases n
        · exact Fin.elim0 z
        · rfl
      simp only [lowDraw,he]
      rw [Fin.sum_univ_eq_sum_range (fun i => hit (d ≤ L ∧ i < 2^(L-d)))]
      have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le L d)
      rw [← sum_range_add_sum_Ico _ hl]
      have he : (∑ i ∈ Ico (2^(L-d)) (2^L), hit (d ≤ L ∧ i < 2^(L-d))) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [hit,not_lt.mpr (mem_Ico.mp hi).1]
      rw [he,add_zero]
      refine Eq.trans (sum_congr rfl (g:=fun _ => (1:ℝ)) fun i hi => ?_) ?_
      · simp [hit,hd,mem_range.mp hi]
      · simp
    rw [sampleMean,hh, ZMod.card,Nat.cast_pow,Nat.cast_ofNat,
      show (2:ℝ)^(L-d)/(2:ℝ)^L=1/2^d by
        rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel hd,one_mul],
      sub_self,abs_zero]
    positivity
  · simp only [sampleMean,hit,lowDraw,hd,false_and,↓reduceIte,sum_const_zero,
      zero_div,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 1/(2:ℝ)^d)]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

def lowTest (v : Word d × Word L) := decide (v.1.val ≤ L ∧ v.2.val < 2^(L-v.1.val))

private theorem zero_high (L : ℕ) :
    Computes (fun z : LinearQFT.Bits L × Word L =>
      decide ((hiMask L z.1).val + z.2.val < 2^L)) (1000*(L+4)) := by
  have ha := ExactWord.field ((hiMask_proj L).comp (Projection.fst (B:=Word L))) (by omega : L+3 ≤ L+4)
  have hb := ExactWord.field (Projection.snd (A:=LinearQFT.Bits L)) (by omega : L ≤ L+4)
  have he (z : LinearQFT.Bits L × Word L) :
      (hiMask L z.1).val + z.2.val < 2^(L+4) := by
    have hu := ZMod.val_lt (hiMask L z.1)
    have hv := ZMod.val_lt z.2
    conv_rhs at hu => rw [pow_add]
    conv_rhs => rw [pow_add]
    omega
  exact ((ha.plus hb he).below (2^L)).mono (by unfold addBudget;omega)

private theorem low_cost (d : ℕ) {w : ℕ} (hl : L < 2^w) :
    Computes (lowTest (d:=d) (L:=L)) (282*d+350+112*2^w+1000*(L+4)) := by
  have hu := ExactWord.field (Projection.fst (B:=Word L)) (le_refl d)
  have hc := (((hu.truncate w).seq (unary_compute L w)).pair
    (Computes.proj Projection.snd)).seq (zero_high L)
  have hh := (hu.below (L+1)).conjunction hc
  convert hh.mono (by omega : _ ≤ 282*d+350+112*2^w+1000*(L+4)) using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  by_cases he : z.1.val ≤ L
  · have hv : (hiMask L (thermometer L z.1.val)).val = 2^L-2^(L-z.1.val) := by
      rw [hiMask_value,ZMod.val_natCast,Nat.mod_eq_of_lt]
      conv_rhs => rw [pow_add]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by have := Nat.two_pow_pos L; omega)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le L z.1.val)
    simp only [lowTest,decide_eq_true_eq,Bool.and_eq_true,ZMod.val_natCast,
      Nat.mod_eq_of_lt (he.trans_lt hl),hv]
    omega
  · simp [lowTest,he,show ¬z.1.val < L+1 by omega]

theorem lowTest_cost (hs : 1 ≤ s) :
    Computes (lowTest (d:=2*logSize s+12) (L:=32*s)) (100000*s) := by
  let L := 32*s
  let w := logSize s+6
  have hl : L < 2^w := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*s)
    unfold L w logSize
    rw [pow_add]
    omega
  have hw : 2^w ≤ 256*s := by
    have hu : 2^logSize s ≤ 4*s :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds hs).2.1).trans
        (by rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega)))
    unfold w
    rw [pow_add]
    omega
  have hsmall : logSize s ≤ 4*s := by
    have := Nat.lt_two_pow_self (n:=logSize s)
    unfold w at hw
    rw [pow_add] at hw
    omega
  exact (low_cost (2*logSize s+12) hl).mono (by unfold L; omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
