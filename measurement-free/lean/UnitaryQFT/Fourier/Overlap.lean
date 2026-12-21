import UnitaryQFT.Fourier.Words

/-!
# Comparing the two orders of the word couplings (Appendix C)

We group the words into k+1 consecutive pairs. Thus there are k comparisons,
one for the first word of each pair except the first. The amplitudes below
are the unique-path formulas before the final word transforms and reversal.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped ComplexConjugate

variable {q k : ℕ}

def high (u : Word q) := u.val / 2^(q/2)

def wordCoupling (q z : ℕ) : Sq (Word q) :=
  (qft q)ᴴ * diagonal (fun h : Word q => turn ((h.val:ℝ) * z / (2^q * 2^(q/2)))) * qft q

theorem wordCoupling_gram (q z : ℕ) :
    (wordCoupling q z)ᴴ * wordCoupling q z = 1 := by
  let d := fun h : Word q => turn ((h.val:ℝ) * z / (2^q * 2^(q/2)))
  have hd : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext h
    simp [Pi.star_apply, Complex.conj_mul', d, turn]
  change ((qft q)ᴴ * diagonal d * qft q)ᴴ * ((qft q)ᴴ * diagonal d * qft q) = 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (qft q),
    ← Matrix.mul_assoc (qft q), qft_cogram, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d)ᴴ,
    hd, Matrix.one_mul, qft_gram]

private theorem column_norm (A : Sq (Word q)) (h : Aᴴ * A = 1) (u : Word q) :
    ∑ w, ‖A w u‖^2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', Matrix.one_apply_eq, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_one] using congrArg (fun M => M u u) h

abbrev Pair (q : ℕ) := Word q × Word q
abbrev Pairs (q k : ℕ) := Fin (k+1) → Pair q

/-- The gate on word 2i+2 reads the high half of the next word. The
final word is never a target. -/
def evenGate (u : Pairs q k) (i : Fin (k+1)) : Sq (Word q) :=
  if h : i.val+1 < k+1 then wordCoupling q (high (u ⟨i.val+1,h⟩).1) else 1

theorem evenGate_norm (u : Pairs q k) (i : Fin (k+1)) (x : Word q) :
    ∑ y, ‖evenGate u i y x‖^2 = 1 := by
  refine column_norm _ ?_ _
  unfold evenGate
  split
  · exact wordCoupling_gram _ _
  · simp

/-- The ordered couplings read only the original words. -/
def ordered (q k : ℕ) : Sq (Pairs q k) :=
  Matrix.of fun w u => ∏ i,
    wordCoupling q (high (u i).2) (w i).1 (u i).1 * evenGate u i (w i).2 (u i).2

/-- The second layer sees the updated odd words. The mask is the
comparison register projected onto zero. -/
def testedLayers (q k : ℕ) : Sq (Pairs q k) :=
  Matrix.of fun w u => ∏ i,
    if i = 0 ∨ high (u i).1 = high (w i).1 then
      wordCoupling q (high (u i).2) (w i).1 (u i).1 * evenGate w i (w i).2 (u i).2
    else 0

/-- The identity for retained entries in Appendix C. -/
theorem retained_entries (u w : Pairs q k) :
    testedLayers q k w u = ∏ i,
      if i = 0 ∨ high (u i).1 = high (w i).1 then
        wordCoupling q (high (u i).2) (w i).1 (u i).1 * evenGate u i (w i).2 (u i).2
      else 0 := by
  rw [testedLayers, Matrix.of_apply, prod_ite_zero, prod_ite_zero]
  split
  next h =>
    refine prod_congr rfl fun i _ => ?_
    have he : evenGate u i = evenGate w i := by
      unfold evenGate
      split
      next h' =>
        let j : Fin (k+1) := ⟨i.val+1,h'⟩
        have hj : j ≠ 0 := fun h0 => Nat.succ_ne_zero i.val (congrArg Fin.val h0)
        rw [(h j (mem_univ _)).resolve_left hj]
      · rfl
    rw [he]
  · rfl

/-- Probability of the odd output y, with a failed test counted as zero. -/
def oddWeight (i : Fin (k+1)) (u : Pair q) (y : Word q) : ℝ :=
  if i = 0 ∨ high u.1 = high y then ‖wordCoupling q (high u.2) y u.1‖^2 else 0

theorem comparison_weight (u w : Pairs q k) :
    conj (ordered q k w u) * testedLayers q k w u =
      ↑(∏ i, oddWeight i (u i) (w i).1 * ‖evenGate u i (w i).2 (u i).2‖^2) := by
  rw [retained_entries, ordered, Matrix.of_apply, map_prod, ← prod_mul_distrib,
      Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  unfold oddWeight
  split
  · rw [Complex.conj_mul', norm_mul, ← Complex.ofReal_pow, mul_pow]
  · simp

theorem comparison_sum (u : Pairs q k) :
    (∑ w, conj (ordered q k w u) * testedLayers q k w u) =
      ↑(∏ i, ∑ y, oddWeight i (u i) y) := by
  simp_rw [comparison_weight]
  rw [← Complex.ofReal_sum]
  let f (i : Fin (k+1)) (v : Pair q) :=
    oddWeight i (u i) v.1 * ‖evenGate u i v.2 (u i).2‖^2
  change Complex.ofReal (∑ w : Pairs q k, ∏ i, f i (w i)) = _
  rw [← Fintype.prod_sum f]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [f, ← Finset.mul_sum, evenGate_norm, mul_one]

/-- The probability that the coupling changes the high half, averaged
over a uniform pair of input words. -/
def loss (q : ℕ) : ℝ :=
  (∑ u : Pair q, ∑ y : Word q,
    if high u.1 = high y then 0 else ‖wordCoupling q (high u.2) y u.1‖^2) /
      Fintype.card (Pair q)

theorem loss_nonneg (q : ℕ) : 0 ≤ loss q := by
  refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun y _ => ?_) (by positivity)
  split <;> positivity

theorem untested_prob (q k : ℕ) :
    (∑ u : Pair q, ∑ y, oddWeight (0 : Fin (k+1)) u y) = (Fintype.card (Pair q):ℝ) := by
  simp only [oddWeight, true_or, if_true, column_norm _ (wordCoupling_gram _ _)]
  simp

theorem tested_prob (q : ℕ) (i : Fin k) :
    (∑ u : Pair q, ∑ y, oddWeight i.succ u y) =
      Fintype.card (Pair q) * (1 - loss q) := by
  rw [loss, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity), eq_sub_iff_add_eq,
      ← sum_add_distrib]
  calc
    _ = ∑ _u : Pair q, (1:ℝ) := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib, ← column_norm _ (wordCoupling_gram q (high u.2)) u.1]
      refine sum_congr rfl fun y _ => ?_
      simp only [oddWeight, Fin.succ_ne_zero, false_or]
      split <;> simp
    _ = _ := by simp

theorem loss_le_one (q : ℕ) : loss q ≤ 1 := by
  have h : 0 ≤ (Fintype.card (Pair q):ℝ) * (1 - loss q) := by
    rw [← tested_prob q (0 : Fin 1)]
    refine sum_nonneg fun u _ => sum_nonneg fun y _ => ?_
    unfold oddWeight
    split <;> positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem overlap_trace (q k : ℕ) :
    ((ordered q k)ᴴ * testedLayers q k).trace =
      (Fintype.card (Pairs q k):ℂ) * (1 - (loss q:ℂ))^k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, comparison_sum, ← Complex.ofReal_sum]
  let f (i : Fin (k+1)) (v : Pair q) := ∑ y, oddWeight i v y
  change Complex.ofReal (∑ u : Pairs q k, ∏ i, f i (u i)) = _
  rw [← Fintype.prod_sum f, Fin.prod_univ_succ]
  simp only [f, untested_prob, tested_prob, prod_const, card_univ, Fintype.card_fin,
    Pairs, Fintype.card_pi_const]
  rw [mul_pow]
  push_cast
  ring

/-- The equality in Lemma IV.1. The common final transform U may be any
isometry, including the final word transforms followed by a permutation. -/
theorem comparison_overlap (q k : ℕ) (U : Sq (Pairs q k)) (h : Uᴴ * U = 1) :
    ((U * ordered q k)ᴴ * (U * testedLayers q k)).trace / (2:ℂ)^(q*(2*(k+1))) =
      (1 - (loss q:ℂ))^k := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h,
      Matrix.one_mul, overlap_trace]
  have hc : Fintype.card (Pairs q k) = 2^(q*(2*(k+1))) := by
    unfold Pairs Pair
    rw [Fintype.card_pi_const, Fintype.card_prod, card_word, ← sq,
      ← pow_mul, ← pow_mul]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

end UnitaryQFT
