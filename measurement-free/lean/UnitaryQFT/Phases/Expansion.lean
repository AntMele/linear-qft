import UnitaryQFT.Phases.Average

/-!
# Fourier expansion of low-order products

We derive the expansion on each pair of words, then multiply the expansions.
Only auxiliary positions where a local factor is nonconstant can contribute
to the support of c or d. This gives exact cancellation for the low-order
terms without an assumption about the Fourier coefficients.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J : Type} {s t : ℕ}

abbrev Pair (s : ℕ) := Word s × Word s

def localMode (a b : Pair s) : ℂ := χ (a.1 * b.1 + a.2 * b.2)

def coefficient (f : Pair s → ℂ) (a : Pair s) : ℂ :=
  (∑ b, f b * localMode a (-b)) / ((2:ℂ)^s)^2

theorem mode_sum (b : Pair s) :
    ∑ a, localMode a b = if b = 0 then ((2:ℂ)^s)^2 else 0 := by
  obtain ⟨x, y⟩ := b
  rw [Fintype.sum_prod_type]
  simp only [localMode, χ_add, ← mul_sum, ← sum_mul, χ_orth', Prod.mk_eq_zero]
  split_ifs <;> simp_all [sq]

theorem local_expansion (f : Pair s → ℂ) (b : Pair s) :
    ∑ a, coefficient f a * localMode a b = f b := by
  have he (a : Pair s) :
      coefficient f a * localMode a b =
        (∑ c, f c * localMode a (b - c)) / ((2:ℂ)^s)^2 := by
    rw [coefficient, div_mul_eq_mul_div, sum_mul]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [mul_assoc, localMode, localMode, localMode, ← χ_add]
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    congr 2
    ring
  simp_rw [he]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, mode_sum, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_univ _)]
  field_simp

theorem coefficient_constant (z : ℂ) (a : Pair s) :
    coefficient (fun _ => z) a = if a = 0 then z else 0 := by
  have he (b : Pair s) : localMode a (-b) = localMode b (-a) := by
    simp only [localMode, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul,
      mul_comm a.1, mul_comm a.2]
  unfold coefficient
  simp_rw [he, ← mul_sum, mode_sum, neg_eq_zero]
  split_ifs <;> simp

theorem coefficient_center (f : Pair s → ℂ) :
    coefficient (fun x => f x - coefficient f 0) 0 = 0 := by
  simp only [coefficient, sub_mul, sum_sub_distrib, sub_div]
  have hc := coefficient_constant (s := s) (coefficient f 0) 0
  rw [if_pos rfl] at hc
  exact sub_eq_zero.mpr hc.symm

def pairAt (a : Args I J) : I ⊕ J → Pair s :=
  Sum.elim (fun i => (a.X i, a.Y i)) (fun j => (a.U j, a.Z j))

def factors (f : I ⊕ J → Pair s → ℂ) [Fintype I] [Fintype J] (a : Args I J) : ℂ :=
  ∏ i, f i (pairAt a i)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def label (w : I → Word s) : I → ℤ := fun i => (w i).val

omit [DecidableEq I] in
theorem label_zero (w : I → Word s) (i : I) :
    i ∈ supp s (label w) ↔ w i ≠ 0 := by
  rw [mem_supp]
  have he := ZMod.intCast_zmod_eq_zero_iff_dvd (label w i) (2^s)
  simp only [label, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat] at he
  exact not_congr he.symm

omit [DecidableEq I] in
theorem mode_dot (u : I → Word s) (x : I → ℤ) :
    χ ((label u ⬝ᵥ x : ℤ) : Word s) = ∏ i, χ (u i * (x i : Word s)) := by
  simp only [dotProduct, label, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, χ_sum]

def jointMode (α : I ⊕ J → Pair s) : Args I J → ℂ :=
  mode s (label fun i => (α (.inl i)).1) (label fun i => (α (.inl i)).2)
    (label fun j => (α (.inr j)).1) (label fun j => (α (.inr j)).2)

omit [DecidableEq I] [DecidableEq J] in
theorem joint_mode_eq (α : I ⊕ J → Pair s) (a : Args I J) :
    jointMode α a = ∏ i, localMode (α i) (pairAt a i) := by
  rw [Fintype.prod_sum_type]
  simp only [jointMode, mode, Int.cast_add, χ_add, mode_dot, localMode, pairAt,
    Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, mul_assoc]

theorem factors_expansion (f : I ⊕ J → Pair s → ℂ) :
    factors f = ∑ α : I ⊕ J → Pair s, (∏ i, coefficient (f i) (α i)) • jointMode α := by
  funext a
  unfold factors
  conv_lhs =>
    arg 2
    ext i
    rw [← local_expansion (f i)]
  rw [Fintype.prod_sum (fun i (b : Pair s) => coefficient (f i) b * localMode b (pairAt a i))]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, joint_mode_eq, prod_mul_distrib]

/-- Every product with at most t nonconstant auxiliary factors averages to
the product of the individual means. -/
theorem signed_sparse {G H : Matrix J I ℤ} (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y : I → ℤ)
    (h : BinaryDistance (encoder G H) t)
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (f : I ⊕ J → Pair s → ℂ) (S : Finset (I ⊕ J)) (hs : S.card ≤ t)
    (hf : ∀ j, Sum.inr j ∉ S → ∃ z, f (.inr j) = fun _ => z) :
    signed s t G H L rows x y (factors f) = ∏ i, coefficient (f i) 0 := by
  rw [factors_expansion, map_sum, sum_eq_single (0 : I ⊕ J → Pair s)]
  · have h₀ : ∀ {K : Type} [Fintype K], supp s (label (fun _ : K => (0 : Word s))) = ∅ := by
      intro K _
      simp [supp_eq_empty, label]
    rw [map_smul, smul_eq_mul, jointMode, signed_mode, signed_character_eq _ _ _ _ _ _ _ _ h hrows]
    all_goals simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, h₀, card_empty, Nat.zero_le,
      and_self, ↓reduceIte, mul_one]
  · intro α _ hα
    rw [map_smul, smul_eq_mul]
    by_cases hw : (∏ i, coefficient (f i) (α i)) = 0
    · rw [hw, zero_mul]
    have hactive (j : J) (hj : α (.inr j) ≠ 0) : Sum.inr j ∈ S := by
      by_contra hn
      obtain ⟨z, hz⟩ := hf j hn
      exact hw (prod_eq_zero (mem_univ (.inr j)) (by rw [hz, coefficient_constant, if_neg hj]))
    have hcard (π : Pair s → Word s) (hπ : π 0 = 0) :
        (supp s (label (fun j => π (α (.inr j))))).card ≤ t := by
      refine le_trans (card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn) hs
      intro j hj
      apply hactive j
      rw [Finset.mem_coe, label_zero] at hj
      exact fun he => hj (he ▸ hπ)
    rw [jointMode, signed_mode, signed_character_eq _ _ _ _ _ _ _ _ h hrows
      (hcard Prod.fst rfl) (hcard Prod.snd rfl), if_neg, mul_zero]
    intro he
    apply hα
    have hz {K : Type} [Fintype K] {w : K → Word s}
        (h : supp s (label w) = ∅) (i : K) : w i = 0 := by
      by_contra hn
      have hi := (label_zero w i).mpr hn
      simp only [h, notMem_empty] at hi
    funext i
    rcases i with i | i
    · exact Prod.ext (hz he.1 i) (hz he.2.1 i)
    · exact Prod.ext (hz he.2.2.1 i) (hz he.2.2.2 i)
  · simp

end UnitaryQFT.Batch
