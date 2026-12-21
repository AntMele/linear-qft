import LinearQFT.Fourier.Digits

/-!
# Shifting the arguments of a batch of product phases

Appendix D. We work with integer representatives. The identities of exponents
hold over every commutative ring, including the dyadic residue ring. A Fourier
label survives the uniform shift precisely when its coefficient on the shift
vanishes modulo the word size.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J : Type} [Fintype I] [Fintype J]

section Ring

variable {R : Type} [CommRing R]

theorem transpose_dot (G : Matrix J I R) (u : I → R) (r : J → R) :
    u ⬝ᵥ Gᵀ *ᵥ r = (G *ᵥ u) ⬝ᵥ r := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem skew_zero (K : Matrix J J R) (r : J → R) :
    r ⬝ᵥ (K - Kᵀ) *ᵥ r = 0 := by
  rw [sub_mulVec, dotProduct_sub, transpose_dot, dotProduct_comm (K *ᵥ r), sub_self]

/-- The extra pairs compensate exactly for the two shifts, for every choice of K. -/
theorem phase_preserved (G H : Matrix J I R) (K : Matrix J J R)
    (x y : I → R) (r : J → R) :
    let X := x + Gᵀ *ᵥ r
    let Y := y + Hᵀ *ᵥ r
    let U := -r
    let Z := G *ᵥ Y + H *ᵥ x + (K - Kᵀ) *ᵥ r
    X ⬝ᵥ Y + U ⬝ᵥ Z = x ⬝ᵥ y := by
  dsimp only
  rw [add_dotProduct, dotProduct_comm (Gᵀ *ᵥ r), transpose_dot, dotProduct_add,
    transpose_dot, neg_dotProduct, dotProduct_add, skew_zero, dotProduct_add,
    dotProduct_comm r (G *ᵥ _), dotProduct_comm r (H *ᵥ _)]
  ring

/-- The extra phases used by the projection in Appendix J. -/
theorem compensate (E : Matrix J I R) (U Z : I → R) (z : J → R) :
    U ⬝ᵥ (Z + Eᵀ *ᵥ z) + z ⬝ᵥ (-(E *ᵥ U)) = U ⬝ᵥ Z := by
  rw [dotProduct_add, transpose_dot, dotProduct_neg, dotProduct_comm z]
  ring

def check (G H : Matrix J I R) (L : Matrix J J R)
    (u v : I → R) (c d : J → R) : J → R :=
  G *ᵥ u + H *ᵥ v - c + (H * Gᵀ + Lᵀ) *ᵥ d

def offset (G H : Matrix J I R) (x y u v : I → R) (d : J → R) : R :=
  u ⬝ᵥ x + v ⬝ᵥ y + d ⬝ᵥ (G *ᵥ y + H *ᵥ x)

def exponent (G H : Matrix J I R) (L : Matrix J J R)
    (x y u v : I → R) (c d r : J → R) : R :=
  u ⬝ᵥ (x + Gᵀ *ᵥ r) + v ⬝ᵥ (y + Hᵀ *ᵥ r) + c ⬝ᵥ (-r) +
  d ⬝ᵥ (G *ᵥ (y + Hᵀ *ᵥ r) + H *ᵥ x + L *ᵥ r)

/-- Separate the shift-independent contribution and its linear coefficient. -/
theorem exponent_split (G H : Matrix J I R) (L : Matrix J J R)
    (x y u v : I → R) (c d r : J → R) :
    exponent G H L x y u v c d r = offset G H x y u v d + check G H L u v c d ⬝ᵥ r := by
  unfold exponent offset check
  rw [mulVec_add, add_mulVec, ← mulVec_mulVec]
  simp only [dotProduct_add, dotProduct_neg, add_dotProduct, sub_dotProduct]
  rw [transpose_dot, transpose_dot, dotProduct_mulVec d G (Hᵀ *ᵥ r),
    ← mulVec_transpose G, transpose_dot, dotProduct_mulVec d L, ← mulVec_transpose L]
  ring

end Ring

/-- Nonzero coordinates when reading the bottom s bits of a vector. -/
def supp (s : ℕ) (u : I → ℤ) : Finset I := univ.filter (fun i => ¬(2:ℤ)^s ∣ u i)

@[simp] theorem mem_supp (s : ℕ) (u : I → ℤ) (i : I) :
    i ∈ supp s u ↔ ¬ (2:ℤ)^s ∣ u i := by simp [supp]

theorem supp_eq_empty (s : ℕ) (u : I → ℤ) :
    supp s u = ∅ ↔ ∀ i, (2:ℤ)^s ∣ u i := by
  simp [Finset.eq_empty_iff_forall_notMem]

theorem supp_mono {s t : ℕ} (h : s ≤ t) (u : I → ℤ) :
    supp s u ⊆ supp t u := by
  intro i hi
  simp only [mem_supp] at *
  exact fun H => hi ((pow_dvd_pow _ h).trans H)

/-- The average over one word. -/
def meanChar (s : ℕ) (a : ℤ) : ℂ :=
  (∑ z : Word s, χ ((a : Word s) * z)) / (2:ℂ)^s

theorem meanChar_eq (s : ℕ) (a : ℤ) :
    meanChar s a = if (2:ℤ)^s ∣ a then 1 else 0 := by
  simp only [meanChar, χ_orth, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  split_ifs <;> simp

/-- The uniform average of the shifted character in Appendix D. -/
def shiftAverage [DecidableEq J] (s : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (x y u v : I → ℤ) (c d : J → ℤ) : ℂ :=
  (∑ r : J → Word s, χ ((exponent G H L x y u v c d (fun i => (r i).val) : ℤ) : Word s)) /
    (2^s:ℂ) ^ Fintype.card J

theorem meanDot [DecidableEq J] (s : ℕ) (a : ℤ) (d : J → ℤ) :
    (∑ r : J → Word s, χ ((a + d ⬝ᵥ (fun i => ((r i).val : ℤ)) : ℤ) : Word s)) /
      (2^s:ℂ) ^ Fintype.card J =
    χ (a : Word s) * ∏ i, meanChar s (d i) := by
  have aux (r : J → Word s) :
      χ ((a + d ⬝ᵥ (fun i => ((r i).val : ℤ)) : ℤ) : Word s) =
      χ (a : Word s) * ∏ i, χ ((d i : Word s) * r i) := by
    simp only [dotProduct, Int.cast_add, χ_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [χ_sum]
  simp_rw [aux, meanChar]
  rw [← mul_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.prod_sum (fun i (z : Word s) => χ ((d i : Word s) * z)), mul_div_assoc]

theorem character_average [DecidableEq J] (s : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (x y u v : I → ℤ) (c d : J → ℤ) :
    shiftAverage s G H L x y u v c d =
      if supp s (check G H L u v c d) = ∅ then χ ((offset G H x y u v d : ℤ) : Word s) else 0 := by
  unfold shiftAverage
  simp_rw [exponent_split]
  rw [meanDot]
  split_ifs with h
  · rw [prod_eq_one, mul_one]
    exact fun i _ => by rw [meanChar_eq, if_pos ((supp_eq_empty _ _).mp h i)]
  · rw [supp_eq_empty] at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i), mul_zero]
    rw [meanChar_eq, if_neg hi]

end UnitaryQFT.Batch
