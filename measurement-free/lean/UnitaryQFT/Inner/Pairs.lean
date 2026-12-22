import UnitaryQFT.Inner.Windows

/-! Each omitted bit pair has a positive weight below 2 to the power −h. Smaller chunks and positions beyond the most significant bit are handled by zero padding. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Product.Cyclic.Fixed.Tiny
variable {w h n : ℕ}

def omits (w h i j : ℕ) := decide (j < lowCount w h (i/h))

def gap (w i j : ℕ) := w-(i+j)

theorem gap_large {i j : ℕ} (hh : 0 < h) (he : omits w h i j) :
    h < gap w i j := by
  have ha := Nat.mod_add_div i h
  have hb := Nat.mod_lt i hh
  simp only [omits,decide_eq_true_eq,lowCount] at he
  unfold gap; omega

noncomputable def term (h : ℕ) (u : Shift w) (i j : ℕ) : ℝ :=
  if omits w h i j && bit u.1 i && bit u.2 j then 1/(2:ℝ)^gap w i j else 0

theorem low_bits (y : Word w) (a : ℕ) (ha : a ≤ w) :
    ∑ j : Fin w, (2:ℝ)^j.val * (if j.val < a ∧ bit y j.val then 1 else 0) =
      (↑(y.val%2^a:ℕ) : ℝ) := by
  have hv : ((y.val % 2^a : ℕ) : Word w).val = y.val%2^a := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) ha)
  have he := congrArg (Nat.cast : ℕ → ℝ) (binary_word ((y.val%2^a:ℕ):Word w))
  rw [hv] at he
  push_cast at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  simp [digit_if,bit,Nat.testBit_mod_two_pow]

theorem term_eq (hh : 0 < h) (u : Shift w) (i : ℕ) (l : Fin h) (j : Fin w) :
    term h u (l.val+h*i) j.val =
      2^(h*i) * ((2:ℝ)^l.val * if bit u.1 (l.val+h*i) then 1 else 0) *
        (2^j.val * if j.val < lowCount w h i ∧ bit u.2 j.val then 1 else 0) / 2^w := by
  have he : (l.val+h*i)/h = i := by
    rw [Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt l.isLt,zero_add]
  simp only [term,omits,he,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hj : j.val < lowCount w h i
  · have hh' : (l.val+h*i)+j.val ≤ w := by unfold lowCount at hj;omega
    have hu : (2:ℝ)^w = 2^(gap w (l.val+h*i) j.val) * (2^l.val*2^(h*i)*2^j.val) := by
      rw [←pow_add,←pow_add,←pow_add,gap,Nat.sub_add_cancel hh']
    cases hx : bit u.1 (l.val+h*i) <;> cases hy : bit u.2 j.val <;>
      simp only [hj,hu,and_self,if_true,Bool.false_eq_true,false_and,and_false,if_false,
        mul_one,mul_zero,zero_mul,zero_div]
    field_simp
  · simp [hj]

theorem expand_one (hh : 0 < h) (u : Shift w) (i : ℕ) :
    tail h i u.1 u.2 = ∑ l : Fin h, ∑ j : Fin w, term h u (l.val+h*i) j.val := by
  unfold tail
  rw [←bit_sum,mul_sum,←low_bits u.2 (lowCount w h i) (Nat.sub_le _ _),sum_mul,sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun j _ => (term_eq hh u i l j).symm

theorem omitted_expand (hh : 0 < h) (hw : n*h = w) (u : Shift w) :
    omitted h n u = ∑ x : Fin w, ∑ y : Fin w, term h u x.val y.val := by
  subst w
  rw [←Equiv.sum_comp finProdFinEquiv (fun x : Fin (n*h) =>
    ∑ y : Fin (n*h), term h u x.val y.val),Fintype.sum_prod_type,omitted]
  refine sum_congr rfl fun i _ => ?_
  rw [expand_one hh u]
  refine sum_congr rfl fun j _ => ?_
  have he : (finProdFinEquiv (i,j)).val = j.val+h*i.val := rfl
  rw [he]

end Inner

end UnitaryQFT.Preprocessing.Wired
