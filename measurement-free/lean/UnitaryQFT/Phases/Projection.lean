import UnitaryQFT.Phases.Batch

/-!
# Error-tolerant projection (Appendix J)

An encoder is specified by its integer matrix. The only distance assumption
concerns the binary code. We prove that it holds modulo every power of two,
then evaluate the signed sum on each perturbed Fourier character.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

theorem supp_zero (u : I → ℤ) : supp 0 u = ∅ := by simp [supp_eq_empty]

theorem supp_double (s : ℕ) (u : I → ℤ) :
    supp (s + 1) ((2 : ℤ) • u) = supp s u := by
  ext i
  simp only [mem_supp, pow_succ', Pi.smul_apply, smul_eq_mul,
    Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]

theorem encode_zero (E : Matrix J I ℤ) {u : I → ℤ} (h : supp s u = ∅) :
    supp s (E *ᵥ u) = ∅ := by
  rw [supp_eq_empty] at *
  exact fun j => Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

/-- The nonzero binary inputs have codewords of weight strictly greater than t. -/
def BinaryDistance (E : Matrix J I ℤ) (t : ℕ) : Prop :=
  ∀ u : I → ℤ, supp 1 u ≠ ∅ → t < (supp 1 (E *ᵥ u)).card

/-- Divide out common factors of two until a nonzero binary input remains. -/
theorem lift_distance {E : Matrix J I ℤ} (h : BinaryDistance E t)
    {u : I → ℤ} (hu : supp s u ≠ ∅) : t < (supp s (E *ᵥ u)).card := by
  induction s generalizing u with
  | zero => exact (hu (supp_zero _)).elim
  | succ s ih =>
    by_cases h₁ : supp 1 u = ∅
    · have h₂ : ∀ i, ∃ k, u i = 2 * k := by
        simpa [supp_eq_empty, dvd_def] using h₁
      choose v hv using h₂
      have he : u = (2 : ℤ) • v := funext hv
      rw [he, supp_double] at hu
      rw [he, mulVec_smul, supp_double]
      exact ih hu
    · exact lt_of_lt_of_le (h u h₁) (card_le_card (supp_mono (Nat.succ_pos s) _))

theorem supp_add_le (s : ℕ) (u v : I → ℤ) :
    (supp s (u + v)).card ≤ (supp s u).card + (supp s v).card := by
  classical
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  rw [mem_union]
  by_contra! h
  simp only [mem_supp, not_not] at h
  exact (mem_supp _ _ _).mp hi (dvd_add h.1 h.2)

theorem supp_neg (s : ℕ) (u : I → ℤ) : supp s (-u) = supp s u := by
  ext i
  simp

/-- Up to t corrupt coordinates preserve the test for the zero codeword. -/
theorem noisy_test {E : Matrix J I ℤ} (h : BinaryDistance E (2 * t))
    (u : I → ℤ) {ν : J → ℤ} (hν : (supp s ν).card ≤ t) :
    (supp s (E *ᵥ u + ν)).card ≤ t ↔ supp s u = ∅ := by
  constructor
  · intro hsmall
    by_contra hne
    have hl := lift_distance h hne
    have hr := supp_add_le s (E *ᵥ u + ν) (-ν)
    rw [add_neg_cancel_right, supp_neg] at hr
    omega
  · intro hu
    have hr := supp_add_le s (E *ᵥ u) ν
    rw [encode_zero E hu, card_empty, zero_add] at hr
    exact hr.trans hν

variable [DecidableEq J]

/-- On a character the evaluation at zᵢ = 0 is one. The other factor
is the signed average over the i-th word, with the target frequency removed. -/
def tolerant (t : ℕ) (A : J → ℂ) : ℂ :=
  ∑ S ∈ (univ : Finset J).powerset with S.card ≤ t,
    ∏ i, if i ∈ S then 1 - A i else A i

/-- Only the summand indexed by the exact set of disagreements can survive. -/
theorem tolerant_character (s t : ℕ) (u : J → ℤ) :
    tolerant t (fun i => meanChar s (u i)) =
    if (supp s u).card ≤ t then 1 else 0 := by
  have term (S : Finset J) :
      (∏ i, if i ∈ S then 1 - meanChar s (u i) else meanChar s (u i)) =
      if S = supp s u then (1 : ℂ) else 0 := by
    split_ifs with h
    · subst S
      apply prod_eq_one
      intro i _
      simp only [mem_supp, meanChar_eq]
      split_ifs <;> simp_all
    · obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext h)
      apply prod_eq_zero (mem_univ i)
      simp only [mem_supp] at hi
      rw [meanChar_eq]
      split_ifs <;> simp_all
  unfold tolerant
  simp_rw [term]
  rw [sum_ite_eq']
  simp

variable [DecidableEq I]

/-- The signed test in Appendix J on frequency E d + ν with target E q. -/
theorem tolerant_projection {E : Matrix J I ℤ} (h : BinaryDistance E (2 * t))
    (d q : I → ℤ) {ν : J → ℤ} (hν : (supp s ν).card ≤ t) :
    tolerant t (fun i => meanChar s ((E *ᵥ d + ν - E *ᵥ q) i)) =
    if supp s (d - q) = ∅ then 1 else 0 := by
  rw [tolerant_character, add_sub_right_comm, ← mulVec_sub]
  simp only [noisy_test h _ hν]

/-- The coefficients of the truncated compensating product sum to one
when its value at zero is one. They all give the same projection. -/
theorem projected_sum {α : Type} (terms : Finset α)
    (a : α → ℂ) (ν : α → J → ℤ) (h₀ : ∑ k ∈ terms, a k = 1)
    (hν : ∀ k ∈ terms, (supp s (ν k)).card ≤ t)
    {E : Matrix J I ℤ} (h : BinaryDistance E (2 * t)) (d q : I → ℤ) :
    (∑ k ∈ terms, a k *
      tolerant t (fun i => meanChar s ((E *ᵥ d + ν k - E *ᵥ q) i))) =
    if supp s (d - q) = ∅ then 1 else 0 := by
  calc
    _ = ∑ k ∈ terms, a k * (if supp s (d - q) = ∅ then (1 : ℂ) else 0) := by
      exact sum_congr rfl fun k hk => congrArg (a k * ·) (tolerant_projection h d q (hν k hk))
    _ = _ := by rw [← sum_mul, h₀, one_mul]

end UnitaryQFT.Batch
