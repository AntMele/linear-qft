import UnitaryQFT.Product.MaskTranslates
import UnitaryQFT.Shifts.SeedPlane

/-! The integer transpose of the check matrix is a valid triangular
mask. Separating the low bits from the quotient works even when an
integer coefficient is negative. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Seed
open scoped Real Classical ComplexConjugate

variable {k C m : ℕ} {R : Type}

theorem bit_plus (x : Word m) (j : Fin m) (n : ℤ) :
    bit (x + 2^j.val * (n : Word m)) j = (bit x j ^^ oddBit n) := by
  induction n using Int.induction_on with
  | zero => simp [oddBit]
  | succ i ih =>
    rw [show (x + 2^j.val * ((i:ℤ)+1 : ℤ) : Word m) =
        2^j.val + (x + 2^j.val * (i:ℤ)) by push_cast; ring, bit_shift,ih,odd_add]
    simp [oddBit]
  | pred i ih =>
    rw [Int.cast_neg] at ih
    have hh := bit_shift (x + 2^j.val * ((- (i:ℤ)-1 : ℤ) : Word m)) j
    rw [show (2^j.val + (x + 2^j.val * (-(i:ℤ)-1 : ℤ)) : Word m) =
        x + 2^j.val * ((-(i:ℤ)) : Word m) by push_cast; ring, ih] at hh
    have ho : oddBit (-(i:ℤ)-1) = !(oddBit (-(i:ℤ))) := by
      rw [sub_eq_add_neg,odd_add, show oddBit (-1) = true by decide]
      simp
    rw [ho]
    simpa using (congrArg Bool.not hh).symm

theorem split_val (x : Word m) (j : Fin m) :
    x = ↑(x.val % 2^j.val) + 2^j.val * ((x.val / 2^j.val : ℕ) : ℤ) := by
  rw [Int.cast_natCast]
  simpa using congrArg (fun z : ℕ => (z : Word m)) (Nat.mod_add_div x.val (2^j.val)).symm

theorem odd_quotient (x : Word m) (j : Fin m) :
    oddBit ((x.val / 2^j.val : ℕ) : ℤ) = bit x j := by
  conv => rhs; rw [split_val x j]
  rw [bit_plus,bit_cast _ j.isLt,Nat.testBit_lt_two_pow (Nat.mod_lt _ (by positivity))]
  simp

def low (r : Planes R m) (j : Fin m) (i : R) : ℕ := (decodePlanes r i).val % 2^j.val

theorem low_eq (r t : Planes R m) (j : Fin m) (h : ∀ l, l < j → r l = t l) :
    low r j = low t j := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro l
  unfold low
  by_cases hl : l < j.val
  · have hh := congrFun (h ⟨l,hl.trans j.isLt⟩ hl) i
    rw [← planes_decode r,← planes_decode t] at hh
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and] using hh
  · simp [Nat.testBit_mod_two_pow,hl]

variable [Fintype R] (F : Seed.Family k C R)

def translate (r : Planes R m) : Grid (2^m) (Fin k) :=
  fun i => ∑ l, (F.check l i : Word m) * decodePlanes r l

def carry (x : Grid (2^m) (Fin k)) (r : Planes R m) (j : Fin m) : Bits k :=
  fun i => bit (x i + ∑ l, (F.check l i : Word m) * low r j l) j

theorem carry_low (x : Grid (2^m) (Fin k)) (j : Fin m) (r t : Planes R m)
    (h : ∀ l, l < j → r l = t l) : carry F x r j = carry F x t j := by
  unfold carry
  rw [low_eq r t j h]

theorem bit_translate (x : Grid (2^m) (Fin k)) (r : Planes R m) (j : Fin m) (i : Fin k) :
    bit (x i + translate F r i) j =
      (carry F x r j i ^^ oddBit (∑ l, F.check l i * (if r j l then 1 else 0))) := by
  let d := fun l => ((decodePlanes r l).val / 2^j.val : ℕ)
  let n : ℤ := ∑ l, F.check l i * (d l : ℤ)
  have he : x i + translate F r i =
      (x i + ∑ l, (F.check l i : Word m) * low r j l) + 2^j.val * (n : Word m) := by
    simp only [n,translate,Int.cast_sum,Int.cast_mul,add_assoc,mul_sum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    unfold low d
    conv => lhs; rhs; rw [split_val (decodePlanes r l) j]
    ring
  have hn : oddBit n = oddBit (∑ l, F.check l i * (if r j l then 1 else 0)) := by
    by_contra h
    apply (odd_sub _ _).mp h
    unfold n
    rw [← sum_sub_distrib]
    refine dvd_sum fun l _ => ?_
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have hu : oddBit (d l : ℤ) = r j l := by
      rw [show oddBit (d l : ℤ) = _ from odd_quotient (decodePlanes r l) j]
      exact congrFun (congrFun (planes_decode r) j) l
    by_contra hh
    apply (odd_sub _ _).mpr hh
    rw [hu]
    cases r j l <;> decide
  rw [he,bit_plus,hn]
  rfl

theorem mask_linear (x : Grid (2^m) (Fin k)) (r : Planes R m) (j : Fin m) :
    maskEquiv (translate F) (x,r) j = maskPlane F.check (carry F x r j) (r j) := by
  funext i
  cases i with
  | inl i => exact bit_translate F x r j i
  | inr i => rfl

variable [DecidableEq R] (a : Fin m → (Fin k ⊕ R) → ℝ)

theorem accepted_norm (L : ℝ) (x : Grid (2^m) (Fin k)) :
    ∑ s, ‖F.accepted a (maskEquiv (translate F)) L x s‖^2 ≤ 1 :=
  F.accepted_norm a _ _ _ (F.triangular a _ (carry F) (carry_low F) (mask_linear F) x)

theorem uniform_linear {w : ℕ} (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (e : Grid (2^m) (Fin k) ≃ Grid (2^m) (Fin k)) :
    ‖(∑ t, ∑ s, F.accepted a (maskEquiv (translate F)) L (e t) s *
      conj (F.accepted a (maskEquiv (translate F)) L t s)) /
      (Fintype.card (Grid (2^m) (Fin k)) : ℂ) - 1‖ ≤ 2*eta k m L :=
  F.uniform_mask a _ hw h hl (carry F) (carry_low F) (mask_linear F) e

end UnitaryQFT.Product.Mask
