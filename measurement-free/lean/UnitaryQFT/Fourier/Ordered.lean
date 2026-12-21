import UnitaryQFT.Fourier.Paths

/-!
# The ordered circuit with its final word transforms

The final reversal is a change of output indices, handled in the
packing lemma. Here all pairs are in the order of the input.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped ComplexConjugate

variable {q k : ℕ}

def finalWords (q k : ℕ) : Sq (Pairs q k) :=
  Matrix.of fun y w => ∏ i,
    qft q (y i).1 (w i).1 * qft q (y i).2 (w i).2

/-- Summing over the intermediate pairs separates into independent sums
over the two words of each pair. -/
theorem sum_pairs (a b : Fin (k+1) → Word q → ℂ) :
    (∑ w : Pairs q k, ∏ i, a i (w i).1 * b i (w i).2) =
      ∏ i, (∑ s, a i s) * (∑ t, b i t) := by
  let f (i : Fin (k+1)) (v : Pair q) := a i v.1 * b i v.2
  change (∑ w : Pairs q k, ∏ i, f i (w i)) = _
  rw [← Fintype.prod_sum f]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [f, Finset.mul_sum]

theorem finalWords_gram (q k : ℕ) : (finalWords q k)ᴴ * finalWords q k = 1 := by
  have one (u v : Word q) : (∑ z, conj (qft q z u) * qft q z v) =
      if u = v then (1:ℂ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply] using congrArg (fun M => M u v) (qft_gram q)
  ext w u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    finalWords, Matrix.of_apply, map_prod, map_mul, ← prod_mul_distrib]
  let a (i : Fin (k+1)) (s : Word q) := conj (qft q s (w i).1) * qft q s (u i).1
  let b (i : Fin (k+1)) (s : Word q) := conj (qft q s (w i).2) * qft q s (u i).2
  calc
    _ = ∑ v : Pairs q k, ∏ i, a i (v i).1 * b i (v i).2 := by
      refine sum_congr rfl fun v _ => prod_congr rfl fun i _ => ?_
      exact mul_mul_mul_comm _ _ _ _
    _ = ∏ i, if w i = u i then (1:ℂ) else 0 := by
      rw [sum_pairs]
      refine prod_congr rfl fun i _ => ?_
      unfold a b
      simp only [one, Prod.ext_iff]
      split_ifs <;> simp_all
    _ = _ := by
      rw [prod_boole, Matrix.one_apply]
      simp [funext_iff]

def control (u : Pairs q k) (i : Fin (k+1)) :=
  if h : i.val+1 < k+1 then high (u ⟨i.val+1,h⟩).1 else 0

theorem evenGate_control (u : Pairs q k) (i : Fin (k+1)) :
    evenGate u i = wordCoupling q (control u i) := by
  unfold evenGate control
  split
  · rfl
  · simp [wordCoupling, Matrix.diagonal_one, qft_gram]

def localAngle (u y : Word q) (z : ℕ) : ℝ :=
  (u.val:ℝ) * y.val / 2^q + (z:ℝ) * y.val / (2^q * 2^(q/2))

theorem final_gate (u y : Word q) (z : ℕ) :
    (∑ w, qft q y w * wordCoupling q z w u) = sc q * turn (localAngle u y z) := by
  rw [← Matrix.mul_apply, wordCoupling, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    qft_cogram, Matrix.one_mul, Matrix.diagonal_mul, qft_apply, localAngle, turn_add]
  have hχ : χ (u*y) = turn ((u.val:ℝ) * y.val / 2^q) := by
    rw [← Nat.cast_mul, ← χ_nat, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hχ, mul_comm (y.val:ℝ) (z:ℝ)]
  ring

def pairAngle (u y : Pairs q k) (i : Fin (k+1)) : ℝ :=
  localAngle (u i).1 (y i).1 (high (u i).2) + localAngle (u i).2 (y i).2 (control u i)

private theorem paired_scale (q n : ℕ) :
    (sc q * sc q)^n = sc (q * (2*n)) := by
  induction n with
  | zero => simp [sc_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.mul_succ 2, Nat.mul_add, sc_add, Nat.mul_two q, sc_add q q]

theorem ordered_entry (y u : Pairs q k) :
    (finalWords q k * ordered q k) y u =
      sc (q * (2*(k+1))) * turn (∑ i, pairAngle u y i) := by
  let a (i : Fin (k+1)) (w : Word q) :=
    qft q (y i).1 w * wordCoupling q (high (u i).2) w (u i).1
  let b (i : Fin (k+1)) (w : Word q) :=
    qft q (y i).2 w * wordCoupling q (control u i) w (u i).2
  calc
    _ = ∑ w : Pairs q k, ∏ i, a i (w i).1 * b i (w i).2 := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun w _ => ?_
      simp only [finalWords, ordered, Matrix.of_apply, ← prod_mul_distrib, evenGate_control]
      exact prod_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
    _ = ∏ i, ((sc q * sc q) * turn (pairAngle u y i)) := by
      rw [sum_pairs]
      refine prod_congr rfl fun i _ => ?_
      unfold a b pairAngle
      rw [final_gate, final_gate, turn_add]
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, paired_scale]
      congr 1
      generalize (univ : Finset (Fin (k+1))) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, turn_add, ih]

end UnitaryQFT
