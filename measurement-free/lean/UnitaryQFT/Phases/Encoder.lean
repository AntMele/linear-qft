import UnitaryQFT.Phases.Compressor

/-!
# Recursion for the binary encoder (Appendix J)

For n = 4m we output x, the recursively encoded z = Gₘ(Cₙ x), and
Cₙ applied to z padded with zeros. Padding to n lets us reuse exactly the
same compressor at both ends. We bound the addition counts for the encoder
and its transpose and handle arbitrary input lengths by one more padding.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT LinearQFT.Expanders

variable {I J : Type} [Fintype I] [Fintype J] {η : ℝ} {m n : ℕ}

def Distance (η : ℝ) (A : Matrix J I ℤ) : Prop :=
  ∀ x, 0 < wt x → η * Fintype.card I ≤ (wt (A *ᵥ x) : ℝ)

theorem Distance.toBinary {A : Matrix J I ℤ} (h : Distance η A)
    {t : ℕ} (ht : (t:ℝ) < η * Fintype.card I) : BinaryDistance A t := by
  intro x hx
  have he := lt_of_lt_of_le ht (h x (card_pos.mpr (nonempty_iff_ne_empty.mpr hx)))
  exact_mod_cast he

def recurse [DecidableEq J] (A : Matrix J (Fin m) ℤ) (C : Matrix (Fin m) (Fin n) ℤ)
    (e : J ↪ Fin n) : Matrix (Fin n ⊕ J ⊕ Fin m) (Fin n) ℤ :=
  stack 1 (stack 1 (C * padding e) * (A * C))

theorem recurse_cost [DecidableEq J] {A : Matrix J (Fin m) ℤ} {C : Matrix (Fin m) (Fin n) ℤ}
    (e : J ↪ Fin n) (hn : n = 4*m) (hj : Fintype.card J ≤ 2*m)
    (ha : Both A (4096*m)) (hc : Both C (1024*n)) :
    Both (recurse A C e) (4096*n) := by
  have hpost := both_one.pair ((both_padding e).seq hc)
  have he := both_one.pair ((hc.seq ha).seq hpost)
  unfold recurse
  apply he.mono
  simp only [Fintype.card_fin]
  omega

theorem recurse_distance [DecidableEq J] {A : Matrix J (Fin m) ℤ} {C : Matrix (Fin m) (Fin n) ℤ}
    (e : J ↪ Fin n) (hn : n = 4*m) (hη : η ≤ μ) (ha : Distance η A)
    (hc : ∀ x, (wt x : ℝ) ≤ μ * n → 4 * wt x ≤ wt (C *ᵥ x)) :
    Distance η (recurse A C e) := by
  intro x hx
  rw [Fintype.card_fin]
  let z := A *ᵥ C *ᵥ x
  have he := wt_stack (1 : Matrix (Fin n) (Fin n) ℤ) (stack (1 : Matrix J J ℤ) (C * padding e) * (A * C)) x
  rw [one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at he
  have hz := wt_stack (1 : Matrix J J ℤ) (C * padding e) z
  rw [one_mulVec, ← mulVec_mulVec] at hz
  have hu : η * n ≤ μ * n := mul_le_mul_of_nonneg_right hη (by positivity)
  by_cases h : η * n ≤ (wt x : ℝ)
  · exact h.trans (Nat.cast_le.mpr he.1)
  apply le_trans _ (Nat.cast_le.mpr he.2)
  by_cases h' : η * n ≤ (wt z : ℝ)
  · exact h'.trans (Nat.cast_le.mpr hz.1)
  apply le_trans _ (Nat.cast_le.mpr hz.2)
  have hc' := hc x ((not_le.mp h).le.trans hu)
  have hz' : η * m ≤ (wt z : ℝ) := by
    simpa only [Fintype.card_fin] using ha (C *ᵥ x) (by omega)
  have hpad : (wt (padding e *ᵥ z) : ℝ) ≤ μ * n := by
    rw [wt_padding]
    exact (not_le.mp h').le.trans hu
  have hfinal := hc _ hpad
  rw [wt_padding] at hfinal
  refine le_trans ?_ (Nat.cast_le.mpr hfinal)
  rw [hn]
  push_cast
  linarith

def rate (K : Seed) : ℝ := min μ (1 / (count 0 K.r : ℝ))

theorem rate_pos (K : Seed) : 0 < rate K := by
  have h : 0 < count 0 K.r := by rw [count_power]; positivity
  exact lt_min mu_pos (by positivity)

/-- The circuit uses at most 4096 additions per input in either direction. -/
theorem geometric_encoder (K : Seed) (p : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (A : Matrix J (Fin (count p K.r)) ℤ),
      Fintype.card J ≤ 2 * count p K.r ∧ Both A (4096 * count p K.r) ∧ Distance (rate K) A := by
  classical
  induction p with
  | zero =>
    refine ⟨Fin (count 0 K.r), inferInstance, 1, by simp; omega,
      both_one.mono (by rw [Fintype.card_fin]; omega), ?_⟩
    intro x hx
    have hn : 0 < count 0 K.r := by rw [count_power]; positivity
    rw [one_mulVec, Fintype.card_fin]
    calc
      _ ≤ (1 / (count 0 K.r : ℝ)) * count 0 K.r :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := by exact_mod_cast hx
  | succ p ih =>
    obtain ⟨J, iJ, A, hj, ha, hd⟩ := ih
    obtain ⟨C, hc, hdist⟩ := compressor K p
    have hn := K.next p
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card J ≤ Fintype.card (Fin (count (p+1) K.r)) by
        rw [Fintype.card_fin]; omega)
    exact ⟨_, inferInstance, recurse A C e,
      by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      recurse_cost e hn hj ha hc, recurse_distance e hn (min_le_left _ _) hd hdist⟩

theorem choose_length (K : Seed) (n : ℕ) :
    ∃ p, n ≤ count p K.r ∧ count p K.r ≤ count 0 K.r + 4*n := by
  have h : ∃ p, n ≤ count p K.r := ⟨n, (K.family.size_gt n).le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => omega
  | succ p =>
    have hp : p < Nat.find h := by omega
    have hh := Nat.find_min h hp
    rw [K.next]
    omega

/-- A family with linear output length, positive relative distance and
linear addition counts in both directions. The same constants work for
every positive input length. -/
theorem linear_encoder :
    ∃ (η : ℝ) (D : ℕ), 0 < η ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (A : Matrix J I ℤ),
        Fintype.card J ≤ D * Fintype.card I ∧
        Both A (D * Fintype.card I) ∧ Distance η A := by
  obtain ⟨K⟩ := seed_exists
  refine ⟨rate K, 1 + 4096*(count 0 K.r + 4), rate_pos K, ?_⟩
  intro I iI ne
  obtain ⟨p, hp, hp'⟩ := choose_length K (Fintype.card I)
  obtain ⟨J, iJ, A, hj, ha, hd⟩ := geometric_encoder K p
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (count p K.r)) by simpa using hp)
  have hu : count p K.r ≤ (count 0 K.r + 4)*Fintype.card I := by
    rw [Nat.add_mul]
    exact hp'.trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ Fintype.card_pos) _)
  refine ⟨J, iJ, A * padding e, ?_, ((both_padding e).seq ha).mono ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · rw [Nat.add_mul, Nat.mul_assoc, one_mul]
    omega
  · intro x hx
    rw [← mulVec_mulVec]
    apply le_trans _ (hd _ (by rw [wt_padding]; exact hx))
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (rate_pos K).le

end UnitaryQFT.Batch
