import UnitaryQFT.Series.Choice

/-! Summing over a list of positions gives a power of the phase. The unused positions contribute equally to the numerator and denominator. -/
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


noncomputable def mass (x : A) (k : ℕ) (u : Locations t K) : ℝ :=
  if p.active x k u then 1/2^(p.exponent k u) else 0

theorem mass_prod (x : A) (k : ℕ) (u : Locations t K) :
    p.mass x k u = ∏ i : Fin K, if i.val < k then p.element x (u i) else 1 := by
  rw [mass]
  split
  next h =>
    rw [exponent,←prod_pow_eq_pow_sum,one_div,←prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp [element,hi,h i hi]
    · simp [hi]
  next h =>
    unfold active at h
    push Not at h
    obtain ⟨i,hi,hu⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [element,hi,hu])).symm

theorem average_mass (x : A) (hk : k ≤ K) :
    (∑ u : Locations t K, p.mass x k u * 2^(2*t*k)) /
      (Fintype.card (Locations t K):ℝ) = (p.value x)^k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  let f (i : Fin (k+a)) (y : PairBits t) := if i.val < k then p.element x y else 1
  have he : (∑ u : Locations t (k+a), p.mass x k u) =
      (p.value x)^k * (Fintype.card (PairBits t):ℝ)^a := by
    change (∑ u : Fin (k+a) → PairBits t, p.mass x k u) = _
    simp_rw [mass_prod]
    rw [←Fintype.prod_sum (κ:=fun _ => PairBits t) f, Fin.prod_univ_add]
    simp [f,value]
  have hc : (Fintype.card (PairBits t):ℝ) = 2^(2*t) := by
    simp [PairBits,two_mul,pow_add]
  rw [←sum_mul,he]
  simp only [Locations,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hc]
  rw [pow_add (2^(2*t):ℝ) k a,pow_mul (2:ℝ) (2*t) k]
  field_simp

noncomputable def exactWeight (x : A) (m k : ℕ) (u : Data s t K) :=
  (p.mass x k u.1 * 2^(2*t*k)) * (digitWeight k u.2 * 2^(2*k*(logSize s+6))) *
    2^(m+3*k)

theorem exact_average (x : A) (hk : k ≤ K) :
    (∑ u : Data s t K, p.exactWeight x m k u) / (Fintype.card (Data s t K):ℝ) =
      (p.value x)^k * (∑ z : Digits s k, digitWeight k z) * 2^(m+3*k) := by
  rw [←p.average_mass x hk,←digit_padded (s:=s) hk]
  simp only [Data,exactWeight,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_mul,←mul_sum]
  ring

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
