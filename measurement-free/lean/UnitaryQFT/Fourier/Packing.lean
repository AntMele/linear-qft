import UnitaryQFT.Fourier.Ordered

/-!
# Numbering the words and applying the final reversal

A single register of width q·2(k+1) is equivalent to k+1 pairs of
q-bit words. Its input and output use opposite word orders.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset

variable {q k : ℕ}

abbrev Register (q k : ℕ) := Word (q * (2*(k+1)))

def part (q x i : ℕ) : Word q := (wordDigit q x i : Word q)

theorem part_val (q x i : ℕ) : (part q x i).val = wordDigit q x i := by
  rw [part, ZMod.val_natCast, wordDigit, Nat.mod_mod]

def packed (q k : ℕ) (reverse : Bool) (x : Register q k) : Pairs q k :=
  let f (i : ℕ) := part q x.val (if reverse then 2*(k+1)-1-i else i)
  fun j => (f (2*j.val), f (2*j.val+1))

private theorem paired_sum {G : Type} [AddCommMonoid G] (n : ℕ) (f : ℕ → G) :
    (∑ i ∈ range (2*n), f i) = ∑ j : Fin n, (f (2*j.val) + f (2*j.val+1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (2*j) + f (2*j+1))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem pack_bijective (q k : ℕ) (reverse : Bool) :
    Function.Bijective (packed q k reverse) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y he
    apply ZMod.val_injective
    let r := 2*(k+1)
    let idx (i : ℕ) := if reverse then r-1-i else i
    let f (u : Register q k) (i : ℕ) := (2^q)^(idx i) * (part q u.val (idx i)).val
    have decomp (u : Register q k) : u.val = ∑ i ∈ range r, f u i := by
      conv_lhs => rw [← word_decomposition q r u]
      simp only [f, idx, part_val]
      cases reverse
      · rfl
      · exact (sum_range_reflect (fun i => (2^q)^i * wordDigit q u.val i) r).symm
    rw [decomp x, decomp y, paired_sum, paired_sum]
    refine sum_congr rfl fun j _ => ?_
    have h₁ : part q x.val (idx (2*j.val)) = part q y.val (idx (2*j.val)) :=
      congrArg Prod.fst (congrFun he j)
    have h₂ : part q x.val (idx (2*j.val+1)) = part q y.val (idx (2*j.val+1)) :=
      congrArg Prod.snd (congrFun he j)
    simp only [f, h₁, h₂]
  · unfold Register Pairs Pair
    rw [Fintype.card_pi_const, Fintype.card_prod, card_word, card_word, ← sq,
      ← pow_mul, ← pow_mul]

def pack (q k : ℕ) (reverse : Bool) : Register q k ≃ Pairs q k :=
  Equiv.ofBijective _ (pack_bijective q k reverse)

private theorem row_terms (q r x y j : ℕ) (hj : j < r) :
    (∑ i ∈ range r, retainedTerm q r (i+j) (wordDigit q x i) y) =
      (wordDigit q x (r-1-j):ℝ) * y / 2^q +
        (if j+1 < r then
          (((wordDigit q x (r-1-(j+1))) / 2^(q/2):ℕ):ℝ) * y / (2^q * 2^(q/2))
        else 0) := by
  let f (i : ℕ) := (wordDigit q x i:ℝ) * y / 2^q
  let g (i : ℕ) := ((wordDigit q x i / 2^(q/2):ℕ):ℝ) * y / (2^q * 2^(q/2))
  have h (i : ℕ) :
      retainedTerm q r (i+j) (wordDigit q x i) y =
        (if i = r-1-j then f i else 0) +
        (if j+1 < r then (if i = r-1-(j+1) then g i else 0) else 0) := by
    unfold retainedTerm
    split_ifs <;> first | omega | simp only [f, g, zero_add, add_zero]
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  by_cases hn : j+1 < r
  · simp only [if_pos hn, sum_ite_eq', if_pos (mem_range.mpr (show r-1-(j+1) < r by omega))]
    rfl
  · simp [hn, f]

private def rowAngle (q r x y j : ℕ) : ℝ :=
  localAngle (part q x (r-1-j)) (part q y j)
    (if j+1 < r then high (part q x (r-1-(j+1))) else 0)

private theorem near_rows (q r : ℕ) (x y : Word (q*r)) :
    near q r x y = ∑ j ∈ range r, rowAngle q r x.val y.val j := by
  unfold near wordPhase
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [row_terms _ _ _ _ _ (mem_range.mp hj)]
  unfold rowAngle localAngle high
  simp only [part_val]
  split <;> simp

theorem packed_angle (x y : Register q k) :
    near q (2*(k+1)) x y =
      ∑ i, pairAngle (pack q k true x) (pack q k false y) i := by
  rw [near_rows, paired_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold pairAngle
  change _ = localAngle (part q x.val (2*(k+1)-1-(2*i.val))) (part q y.val (2*i.val))
      (high (part q x.val (2*(k+1)-1-(2*i.val+1)))) +
    localAngle (part q x.val (2*(k+1)-1-(2*i.val+1))) (part q y.val (2*i.val+1))
      (control (pack q k true x) i)
  unfold rowAngle
  rw [if_pos (show 2*i.val+1 < 2*(k+1) by omega)]
  unfold control
  by_cases hn : i.val+1 < k+1
  · rw [dif_pos hn, if_pos (show 2*i.val+1+1 < 2*(k+1) by omega),
        show 2*i.val+1+1 = 2*(i.val+1) by omega]
    rfl
  · rw [dif_neg hn, if_neg (show ¬ 2*i.val+1+1 < 2*(k+1) by omega)]

/-- Input words are taken most significant first and output words least
significant first. This change of indices includes the final permutation. -/
def reverseOutput (M : Sq (Pairs q k)) : Sq (Register q k) :=
  M.submatrix (pack q k false) (pack q k true)

theorem ordered_retained (q k : ℕ) :
    reverseOutput (finalWords q k * alternating q k (k+1)) =
      retainedMatrix (near q (2*(k+1))) := by
  ext y x
  rw [reverseOutput, Matrix.submatrix_apply, alternating_eq, ordered_entry,
    retainedMatrix, Matrix.of_apply, packed_angle]

theorem overlap_reindex (M N : Sq (Pairs q k)) :
    ((reverseOutput M)ᴴ * reverseOutput N).trace = (Mᴴ * N).trace := by
  rw [reverseOutput, reverseOutput, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp (pack q k true) (fun u => (Mᴴ * N) u u)

def comparisonBlock (q k : ℕ) : Sq (Register q k) :=
  reverseOutput (finalWords q k * twoLayers q k)

/-- Both parts of Lemma IV.1, with V defined by the explicit retained
phase, W₀ by the pair gates and comparisons, and r = 2(k+1). -/
theorem word_overlap (q k : ℕ) (even : q/2 + q/2 = q) :
    ((retainedMatrix (near q (2*(k+1))))ᴴ * comparisonBlock q k).trace /
      (2:ℂ)^(q*(2*(k+1))) = (1 - (loss q:ℂ))^k ∧
    0 ≤ loss q ∧ loss q ≤ 2 * (1 + Real.log ((2:ℝ)^q)) / 2^(q/2) := by
  rw [← ordered_retained, comparisonBlock, overlap_reindex]
  exact circuit_overlap q k even _ (finalWords_gram q k)

/-- Combining Lemmas IV.1 and IV.2, with no free matrices or phases. -/
theorem averaged_comparisons (q k : ℕ) (even : q/2 + q/2 = q) :
    shiftAverage (near q (2*(k+1))) (residual q (2*(k+1))) (comparisonBlock q k) =
      (1 - (loss q:ℂ))^k • qft (q*(2*(k+1))) := by
  rw [word_averaging _ _ even, (word_overlap q k even).1]

end UnitaryQFT
