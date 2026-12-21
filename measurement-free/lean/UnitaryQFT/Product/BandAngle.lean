import UnitaryQFT.Product.TransferSlice

/-! The discarded diagonals of a dyadic product. Each bit contributes
a small angle. Interchanging the two input registers leaves the product
of their phases unchanged. -/
noncomputable section
namespace UnitaryQFT.Product.Band
open LinearQFT Finset Seed
open scoped Real
variable {m : ℕ} {I : Type}

def angle (w : ℕ) (y : I → Word m) (j : Fin m) (i : I) :=
  π * ∑ l : Fin m, if j.val+l.val < m-w ∧ bit (y i) l then
    (2:ℝ)^(j.val+l.val)/(2:ℝ)^m else 0

theorem angle_le (w : ℕ) (y : I → Word m) (j : Fin m) (i : I) :
    |angle w y j i| ≤ π / 2^w := by
  by_cases hj : j.val < m-w
  · let r := m-w-j.val
    have he : angle w y j i = π * (2^j.val * (↑((y i).val % 2^r) : ℝ) / 2^m) := by
      unfold angle
      rw [Fin.sum_univ_eq_sum_range (fun l => if j.val+l < m-w ∧ bit (y i) l then
        (2:ℝ)^(j.val+l)/(2:ℝ)^m else 0)]
      rw [← sum_range_add_sum_Ico _ (show r ≤ m by unfold r; omega),
        sum_eq_zero (s := Ico r m) (by
          intro l hl
          have := (mem_Ico.mp hl).1
          simp [show ¬ j.val+l < m-w by unfold r at *; omega]),add_zero,
        ← binary_prefix,Nat.cast_sum,mul_sum _ _ ((2:ℝ)^j.val),sum_div]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have := mem_range.mp hl
      simp [show j.val+l < m-w by unfold r at *; omega,bit,digit_if,pow_add,ite_div]
    have hb : (↑((y i).val % 2^r) : ℝ) ≤ 2^r := by
      exact_mod_cast (Nat.mod_lt _ (by positivity : 0 < 2^r)).le
    rw [he,abs_of_nonneg (by positivity)]
    calc
      _ ≤ π * (2^j.val * (2:ℝ)^r / 2^m) := by gcongr
      _ = _ := by
        rw [← pow_add,show (2:ℝ)^m = 2^(j.val+r) * 2^w by
          rw [← pow_add]; congr 1; unfold r; omega]
        field_simp
  · have hn (l : Fin m) : ¬ j.val+l.val < m-w := by omega
    simp [angle,hn]
    positivity

theorem omitted (w : ℕ) (x y : I → Word m) (j : Fin m) (i : I) :
    (if bit (x i) j then phase (-(2*angle w y j i)) else 1) =
      ∏ l : Fin m, if j.val+l.val < m-w ∧ bit (x i) j ∧ bit (y i) l then
        turn (-((2:ℝ)^(j.val+l.val)/2^m)) else 1 := by
  cases h : bit (x i) j
  · simp
  · simp only [↓reduceIte,true_and]
    rw [angle,show ∀ z, phase (-(2*(π*z))) = turn (-z) from
      fun z => by unfold turn; congr 1; ring,← sum_neg_distrib,Transfer.turn_sum]
    refine prod_congr rfl fun l _ => ?_
    split <;> simp

theorem symm [Fintype I] (w : ℕ) (x y : I → Word m) :
    Mask.planeSignal (angle w y) (fun _ _ => false) x =
      Mask.planeSignal (angle w x) (fun _ _ => false) y := by
  simp only [Mask.planeSignal,amplitude,signAmplitude,signTerm,Mask.planes,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,mul_one,omitted]
  conv_rhs => rw [prod_comm]
  conv_lhs => rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun j _ => prod_congr rfl fun l _ => ?_
  simp only [Nat.add_comm l.val j.val,and_comm]
end UnitaryQFT.Product.Band
