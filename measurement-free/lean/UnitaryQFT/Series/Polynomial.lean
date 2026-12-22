import UnitaryQFT.Series.Terms

/-! The half-amplitude branch supplies the constant term. The other branch averages all positive degrees, using the same register widths for every term. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}

namespace Parts
variable (p : Parts A t)


noncomputable def sample (x : A) (u : Draw s t m) : ℂ :=
  if u.1 then (hit (p.accepts x m (u.2.1.val+1) u.2.2):ℂ)*Complex.I^(u.2.1.val+1) else 1

noncomputable def outcome (s m : ℕ) (x : A) :=
  (∑ u : Draw s t m, p.sample x u) / (Fintype.card (Draw s t m):ℂ)

theorem word_sum {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    (∑ i : Word m, f i.val) = ∑ i ∈ range (2^m), f i := by
  rw [←Equiv.sum_comp (ZMod.finEquiv (2^m)).toEquiv]
  have he (n : ℕ) [NeZero n] (z : Fin n) : ((ZMod.finEquiv n).toEquiv z).val = z.val := by
    cases n
    · exact Fin.elim0 z
    · rfl
  simp only [he]
  exact Fin.sum_univ_eq_sum_range f _

theorem single_sum (x : A) (i : Word m) :
    (∑ u : Coins s t (2^m), p.sample x (true,i,u)) =
      (p.chance s m (i.val+1) x:ℂ) * Complex.I^(i.val+1) *
        (Fintype.card (Coins s t (2^m)):ℂ) * 2^m := by
  have hc : (Fintype.card (Coins s t (2^m)):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [sample,if_true,chance,sampleMean,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,← sum_mul]
  field_simp

theorem polynomial (s m : ℕ) (x : A) :
    p.outcome s m x =
      (1 + ∑ j ∈ range (2^m), (p.chance s m (j+1) x:ℂ)*Complex.I^(j+1))/2 := by
  let T := Coins s t (2^m)
  have hc : (Fintype.card T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [outcome,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [single_sum,←sum_mul]
  have h₀ (i : Word m) (u : T) : p.sample x (false,i,u) = 1 := rfl
  rw [←word_sum (m:=m) (fun j => (p.chance s m (j+1) x:ℂ)*Complex.I^(j+1))]
  change ((∑ i : Word m, (p.chance s m (i.val+1) x:ℂ)*Complex.I^(i.val+1)) *
    (Fintype.card T:ℂ) * 2^m + ∑ i : Word m, ∑ u : T, p.sample x (false,i,u)) /
      (Fintype.card (Bool × Word m × T):ℂ) = _
  have hc' : Fintype.card (Bool × Word m × T) = 2*(2^m*Fintype.card T) := by
    change Fintype.card (Bool × (Word m × T)) = _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,card_word]
  rw [hc']
  simp only [h₀,sum_const,card_univ,nsmul_eq_mul,mul_one,card_word,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  generalize (∑ i : Word m, (p.chance s m (i.val+1) x:ℂ)*Complex.I^(i.val+1)) = z
  field_simp
  ring

theorem polynomial_error (h : p.Enough s m d) (x : A) :
    ‖p.outcome s m x - (∑ j ∈ range (2^m+1), (p.argument x)^j/j.factorial)/2‖ ≤
      1/(2:ℝ)^(4*s) := by
  rw [p.polynomial,Finset.sum_range_succ',pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    add_comm _ (1:ℂ),←sub_div,add_sub_add_left_eq_sub,←sum_sub_distrib,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum
    (fun j hj => p.complex_error h (Nat.succ_le_iff.mpr (mem_range.mp hj)) (Nat.succ_pos _) x)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : m+4*s ≤ 32*s := by have := (Nat.lt_two_pow_self (n:=m)).trans_le h.count;omega
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  rw [pow_add] at hh
  field_simp
  linarith only [hh]

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
