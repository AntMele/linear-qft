import UnitaryQFT.Shifts.SeedTwist

/-!
Derivation of the transcript estimate for any triangular mask with
binary linear part given by the transpose of the check matrix.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset Matrix
open scoped Real Classical ComplexConjugate

variable {R : Type} [Fintype R] [DecidableEq R] {k C m w : ℕ}

def sign (a : ℤ) := if (2:ℤ) ∣ a then (1:ℂ) else -1

theorem sign_add (a b : ℤ) : sign (a+b) = sign a * sign b := by
  by_cases ha : (2:ℤ) ∣ a <;> by_cases hb : (2:ℤ) ∣ b <;>
    simp [sign,ha,hb] <;> omega

theorem sign_sum (f : R → ℤ) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  suffices ∀ S : Finset R, sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

theorem sign_bit (a : ℤ) (x : Bool) :
    charBit x (oddBit a) = sign (a * (if x then 1 else 0)) := by
  cases x <;> by_cases h : (2:ℤ) ∣ a <;> simp [charBit,sign,oddBit,h]

theorem bit_xor (x y z : Bool) : charBit x (y ^^ z) = charBit x y * charBit x z := by
  cases x <;> cases y <;> cases z <;> simp [charBit]

theorem bit_swap (x y : Bool) : charBit x y = charBit y x := by
  cases x <;> cases y <;> simp [charBit]

def maskPlane (A : Matrix R (Fin k) ℤ) (u : Bits k) (r : R → Bool) : Fin k ⊕ R → Bool :=
  Sum.elim (fun i => u i ^^ oddBit (∑ j, A j i * (if r j then 1 else 0))) r

theorem transpose_sign (A : Matrix R (Fin k) ℤ) (x : Bits k) (r : R → Bool) :
    (∏ i, charBit (x i) (oddBit (∑ j, A j i * (if r j then 1 else 0)))) =
    character (encode A x) r := by
  simp only [sign_bit,sum_mul,sign_sum]
  rw [prod_comm]
  unfold character
  refine prod_congr rfl fun j _ => ?_
  rw [bit_swap,encode,sign_bit,mulVec,dotProduct,sum_mul,sign_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold digits
  congr 1
  ring

namespace Family
variable (F : Family k C R)
theorem plane_sign (u : Bits k) (r s : R → Bool) :
    character (F.candidate s) (maskPlane F.check u r) =
    character s r * character (fun i => F.candidate s (.inl i)) u := by
  let x := fun i => F.candidate s (.inl i)
  rw [character,Fintype.prod_sum_type]
  simp only [maskPlane,Sum.elim_inl,Sum.elim_inr,bit_xor,prod_mul_distrib]
  rw [transpose_sign F.check x r, mul_assoc, mul_comm]
  congr 1
  rw [character,character, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hs : (encode F.check x j ^^ F.candidate s (.inr j)) = s j :=
    congrFun (F.syndrome_candidate s) j
  rw [bit_swap _ (r j),bit_swap _ (r j),← bit_xor,hs,bit_swap]

variable {D : Type} [Fintype D]
variable (a : Fin m → (Fin k ⊕ R) → ℝ)
variable (M : (D × Planes R m) ≃ Planes (Fin k ⊕ R) m)

def offsetBits (d : D → Planes R m → Fin m → Bits k) (u : D) (j : Fin m)
    (r : Planes R m) (s : R → Bool) :=
  character (fun i => F.candidate s (.inl i)) (d u r j)

def triangular (d : D → Planes R m → Fin m → Bits k)
    (low : ∀ u j r t, (∀ l, l < j → r l = t l) → d u r j = d u t j)
    (lin : ∀ u r j, M (u,r) j = maskPlane F.check (d u r j) (r j))
    (u : D) : Twist (F.twist a M u) where
  phase r := ∏ j, ∏ i, if M (u,r) j i then LinearQFT.phase (-(2*a j i)) else 1
  offset := F.offsetBits d u
  offset_norm := by
    intro j r s
    rw [offsetBits,character,norm_prod]
    refine prod_eq_one fun i _ => ?_
    unfold charBit
    split <;> simp
  lower := by
    intro j r t h
    funext s
    rw [offsetBits,offsetBits,low u j r t h]
  split := by
    intro r s
    unfold twist amplitude
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [signAmplitude,signTerm,prod_mul_distrib]
    congr 1
    change character (F.candidate (s j)) (M (u,r) j) = _
    rw [lin u r j,F.plane_sign]
    rfl

theorem uniform_mask [Nonempty D] (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (d : D → Planes R m → Fin m → Bits k)
    (low : ∀ u j r t, (∀ l, l < j → r l = t l) → d u r j = d u t j)
    (lin : ∀ u r j, M (u,r) j = maskPlane F.check (d u r j) (r j)) (e : D ≃ D) :
    ‖(∑ t, ∑ s, F.accepted a M L (e t) s * conj (F.accepted a M L t s)) /
      (Fintype.card D : ℂ) - 1‖ ≤ 2*eta k m L :=
  F.uniform_of_twist a M hw h hl (F.triangular a M d low lin) e

/-- A concrete triangular mask with arbitrary carry bits from lower
planes. The inverse first reads the mask and then undoes the two XORs. -/
def masked (carry : Planes R m → Fin m → Bits k) :
    (Planes (Fin k) m × Planes R m) ≃ Planes (Fin k ⊕ R) m where
  toFun z j := maskPlane F.check (fun i => z.1 j i ^^ carry z.2 j i) (z.2 j)
  invFun x :=
    let r : Planes R m := fun j i => x j (.inr i)
    (fun j i => x j (.inl i) ^^ oddBit (∑ l, F.check l i * (if r j l then 1 else 0))
      ^^ carry r j i, r)
  left_inv := by
    rintro ⟨u,r⟩
    simp [maskPlane]
  right_inv := by
    intro x
    funext j i
    cases i <;> simp [maskPlane]

/-- With this circuit model, no hypothesis about decoding success,
contractivity or a good Fourier expansion remains in the error bound. -/
theorem mask_error (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (carry : Planes R m → Fin m → Bits k)
    (low : ∀ j r t, (∀ l, l < j → r l = t l) → carry r j = carry t j)
    (e : Equiv.Perm (Planes (Fin k) m)) :
    let f := F.accepted a (F.masked carry) L
    ‖(∑ t, ∑ s, f (e t) s * conj (f t s)) /
      (Fintype.card (Planes (Fin k) m) : ℂ) - 1‖ ≤ 2*eta k m L := by
  refine F.uniform_mask a (F.masked carry) hw h hl
    (fun u r j i => u j i ^^ carry r j i) ?_ (fun _ _ _ => rfl) e
  intro u j r t hrt
  simp only [low j r t hrt]

end Family
/-- For cutoff αkm one width suffices simultaneously for every message
length k and word width m. -/
theorem fixed_window (C : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ w : ℕ, 28 ≤ w ∧ ∀ m k : ℕ,
      (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ α*m*k/2 := by
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (2*((C:ℝ)+1)*π^2/α) (by norm_num : (1:ℝ)<4)
  refine ⟨max 28 w,le_max_left _ _,fun m k => ?_⟩
  have ht := (div_lt_iff₀ hα).mp
    (hw.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right 28 w)))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left ht.le
    (show (0:ℝ) ≤ (m:ℝ)*k by positivity)]

theorem tail_exponential {L : ℝ} (h : 0 ≤ L) : tail L ≤ Real.exp (-L/6) := by
  unfold tail
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_two_gt_d9]

end UnitaryQFT.Seed
