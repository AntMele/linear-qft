import UnitaryQFT.Inner.Pairs
import UnitaryQFT.Product.DigitWeight
import UnitaryQFT.Product.DigitCoin

/-! A sparse phase is a sum of dyadic terms. We represent the exponential of the sum by first drawing the degree and then drawing the positions of its factors. -/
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


abbrev PairBits (t : ℕ) := Word t × Word t
abbrev Locations (t K : ℕ) := Fin K → PairBits t
abbrev Data (s t K : ℕ) := Locations t K × Digits s K
abbrev Coins (s t K : ℕ) := Data s t K × Word (32*s)
abbrev Draw (s t m : ℕ) := Bool × Word m × Coins s t (2^m)

structure Parts (A : Type) (t : ℕ) where
  onBit : A → PairBits t → Bool
  places : PairBits t → ℕ

namespace Parts

variable (p : Parts A t)

noncomputable def element (x : A) (i : PairBits t) : ℝ :=
  if p.onBit x i then 1 / 2^p.places i else 0

noncomputable def value (x : A) := ∑ i, p.element x i

structure Enough (s m d : ℕ) : Prop where
  positive : 0 < d
  rare : ∀ x i, p.onBit x i → d+(m+3+2*t+2*(logSize s+6)) ≤ p.places i
  precision : 4*s ≤ d*2^m
  count : 2^m ≤ s

def active (x : A) (k : ℕ) (u : Locations t K) :=
  ∀ i : Fin K, i.val < k → p.onBit x (u i) = true

def exponent (k : ℕ) (u : Locations t K) :=
  ∑ i : Fin K, if i.val < k then p.places (u i) else 0

def fee (s t m k : ℕ) := m + k*(3+2*t+2*(logSize s+6))

def left (m k : ℕ) (v : Data s t K) :=
  p.exponent k v.1 + digitPower k v.2 - fee s t m k

def valid (x : A) (k : ℕ) (v : Data s t K) :=
  p.active x k v.1 ∧ digitPass k v.2

def accepts (x : A) (m k : ℕ) (v : Coins s t K) :=
  p.valid x k v.1 ∧ lowDraw (p.left m k v.1) v.2

theorem charge (h : p.Enough s m d) (hk : k ≤ K) (hk' : 0 < k)
    {x : A} {u : Locations t K} (ha : p.active x k u) :
    fee s t m k ≤ p.exponent k u := by
  let c := m+3+2*t+2*(logSize s+6)
  have he : fee s t m k ≤ k*c := by
    have := Nat.le_mul_of_pos_left m hk'
    unfold c fee
    ring_nf at this ⊢
    omega
  refine he.trans ?_
  have hi : ∑ i : Fin K, (if i.val < k then c else 0) = k*c := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then c else 0),←sum_filter]
    have he : (range K).filter (· < k) = range k := by ext; simp; omega
    rw [he,sum_const,card_range,smul_eq_mul]
  rw [←hi]
  apply sum_le_sum
  intro i _
  split_ifs with h₀
  · exact (Nat.le_add_left _ d).trans (h.rare x _ (ha i h₀))
  · exact le_rfl

theorem bound (h : p.Enough s m d) (x : A) :
    0 ≤ p.value x ∧ 8 * p.value x ≤ 1/(2:ℝ)^d := by
  constructor
  · apply sum_nonneg; intro i _; unfold element; split <;> positivity
  calc
    _ ≤ 8*(∑ _ : PairBits t, 1/(2:ℝ)^(d+3+2*t)) := by
      unfold value
      gcongr with i
      unfold element
      split
      · next hi =>
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by have := h.rare x i hi; omega))
      · positivity
    _ = _ := by
      simp only [PairBits,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,card_word,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,two_mul]
      field_simp
      ring

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
