import UnitaryQFT.Phases.Encoder
import UnitaryQFT.Phases.Product

/-!
# Supplying both encoders and choosing the cutoff

We pad the first code with three groups of rows, keeping the second half
of every group zero. The second encoder protects the extra shifts. The
cutoff is the integer part of a fixed fraction of the number of input pairs.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT
open scoped Matrix.Norms.L2Operator

abbrev Groups (R : Type) := Fin 3 × Bool × R

variable {I R K : Type} [Fintype I] [Fintype R] [Fintype K]

def cutoff (α : ℝ) (n : ℕ) := ⌊α * n⌋₊

structure Codes (α : ℝ) (C : ℕ) (G H : Matrix (Groups R) I ℤ)
    (E : Matrix K (Groups R) ℤ) : Prop where
  input_size : Fintype.card I ≤ C * Fintype.card I
  groups_size : Fintype.card (Groups R) ≤ C * Fintype.card I
  extra_size : Fintype.card K ≤ C * Fintype.card I
  group_cost : Both (encoder G H) (C * Fintype.card I)
  extra_cost : Both E (C * Fintype.card I)
  group_distance : BinaryDistance (encoder G H) (cutoff α (Fintype.card I))
  extra_distance : BinaryDistance E (2 * cutoff α (Fintype.card I))
  zero_rows : ∀ i : Groups R, i.2.1 = true → ∀ k, G i k = 0 ∧ H i k = 0

/-- Linear-size encoders for every positive number of input pairs, with
a common positive cutoff fraction. -/
theorem codes_exist :
    ∃ (α : ℝ) (C : ℕ), 0 < α ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (R K : Type) (_ : Fintype R) (_ : Fintype K)
        (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ), Codes α C G H E := by
  classical
  obtain ⟨η, D, hη, h⟩ := linear_encoder
  let c := 12 * (D + 1)
  let C := (D+1)*c
  refine ⟨η/2, C, by positivity, ?_⟩
  intro I iI ne
  obtain ⟨O, iO, A, ha, hnet, hd⟩ := h (I ⊕ I)
  let R := O ⊕ (I ⊕ I)
  let J := Groups R
  let e : O ↪ J := ⟨fun i => (0, false, .inl i), by intro a b hab; simpa [J, Groups, R] using hab⟩
  let P := padding e * A
  let G := Matrix.of fun j i => P j (Sum.inl i)
  let H := Matrix.of fun j i => P j (Sum.inr i)
  have he : encoder G H = P := by
    ext j i
    cases i <;> rfl
  have hn : Fintype.card I ≤ c * Fintype.card I := Nat.le_mul_of_pos_left _ (by unfold c; omega)
  have hC : c * Fintype.card I ≤ C * Fintype.card I := by
    unfold C
    rw [Nat.mul_assoc (D+1) c]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
  have ht : 2 * Fintype.card I ≤ Fintype.card J ∧ Fintype.card J ≤ c * Fintype.card I := by
    rw [Fintype.card_sum, Nat.mul_add] at ha
    simp only [J, Groups, R, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, c, Nat.mul_assoc, Nat.add_mul, one_mul]
    omega
  have hp : (cutoff (η/2) (Fintype.card I) : ℝ) < η * Fintype.card I := by
    have := Fintype.card_pos (α := I)
    exact lt_of_le_of_lt (Nat.floor_le (by positivity : 0 ≤ η/2 * Fintype.card I))
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  obtain ⟨K, iK, E, hk, hcost, hdis⟩ := h J
  have hbig : D * Fintype.card J ≤ C * Fintype.card I := by
    unfold C
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ht.2
  refine ⟨R, K, inferInstance, iK, G, H, E, hn.trans hC, ht.2.trans hC,
    hk.trans hbig, ?_, hcost.mono hbig, ?_, hdis.toBinary ?_, ?_⟩
  · rw [he]
    apply (hnet.seq (both_padding e)).mono
    apply le_trans _ hC
    rw [Fintype.card_sum, Nat.mul_add] at ha ⊢
    unfold c
    rw [Nat.mul_assoc, Nat.add_mul, one_mul]
    omega
  · rw [he]
    have hP : Distance η P := by
      intro x hx
      rw [show P = padding e * A from rfl, ← mulVec_mulVec, wt_padding]
      exact hd x hx
    apply hP.toBinary
    rw [Fintype.card_sum, Nat.cast_add]
    exact hp.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη.le)
  · have hJ : (2:ℝ) * Fintype.card I ≤ Fintype.card J := by exact_mod_cast ht.1
    push_cast
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hJ hη.le)
    linarith
  · intro j hj k
    have hne (i : O) : e i ≠ j := by
      intro heq
      rw [← heq] at hj
      contradiction
    simp [G, H, P, Matrix.mul_apply, padding, hne]

/-- Sufficient parameters for the exponential rate. The constant C is
independent of the number n of input pairs. -/
theorem cutoff_bound {α : ℝ} {B C : ℕ} (h : (C:ℝ) ≤ B * α) (n : ℕ) :
    C*n ≤ B*(cutoff α n + 1) := by
  have he : α * n ≤ (cutoff α n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hu : (C:ℝ) * n ≤ B * ((cutoff α n : ℝ) + 1) := by
    refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  exact_mod_cast hu

variable [DecidableEq I] [DecidableEq R] [DecidableEq K] {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- With B large enough compared to the encoder constants, the error is at
most 2^(-B(t+1)). No distance, length or zero-row estimates are left to
check once the encoders from `codes_exist` have been chosen. -/
theorem Codes.error {α : ℝ} {C : ℕ} {G H : Matrix (Groups R) I ℤ}
    {E : Matrix K (Groups R) ℤ} (hc : Codes α C G H E)
    (M : Ω → Matrix (Groups R) (Groups R) ℤ)
    (rows : Finset (Groups R) → Finset (Groups R))
    (hr : ∀ S, ∀ i ∈ rows S, i.2.1 = true)
    {s B : ℕ} (hB : 0 < B) (hsize : (C:ℝ) ≤ B * α) (hs : s ≤ B)
    (f : Pair s → ℂ) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    (hδ : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*B)) :
    let t := cutoff α (Fintype.card I)
    ‖batch t G H M E rows (localGate f) -
      ((3/4:ℂ) * coefficient f 0 ^ Fintype.card (I ⊕ Groups R)) •
         diagonal (ideal : Input I s → ℂ)‖ ≤ 1 / 2^(B*(t+1)) := by
  let t := cutoff α (Fintype.card I)
  have hc' : C * Fintype.card I ≤ B * (t+1) := cutoff_bound hsize _
  have hn := hc.input_size.trans hc'
  have hg := hc.groups_size.trans hc'
  have hk := hc.extra_size.trans hc'
  have hu : B ≤ B * (t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have ht : t+1 ≤ B * (t+1) := Nat.le_mul_of_pos_left _ hB
  dsimp only [t] at *
  refine product_phase_bound M rows f hc.group_distance hc.extra_distance
    (fun S i hi => hc.zero_rows i (hr S i hi)) hzero hf hB hδ
    (hs.trans Nat.lt_two_pow_self.le) ?_ ?_
  · rw [Nat.mul_assoc 16]
    omega
  · rw [Fintype.card_sum, Nat.mul_assoc 16]
    omega

end UnitaryQFT.Batch
