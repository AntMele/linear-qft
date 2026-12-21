import UnitaryQFT.Quantum.Flags

/-!
Appendix K, exact matrix implementation of the truncated series.

This is an ideal unitary calculation. The distribution on monomials is
represented by a normalized vector, with arbitrary complex phases. This does
not estimate the cost of preparing that vector or synthesizing those phases.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {X B D : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]

structure BitTests (X D : Type) where
  input : D → X → Bool
  output : D → X → Bool
  coeff : D → ℂ

def BitTests.asTests (T : BitTests X D) : Tests X D where
  input := fun i x => if T.input i x then 1 else 0
  output := fun i y => if T.output i y then 1 else 0
  coeff := T.coeff
  input_bound := by intro i x; split <;> simp
  output_bound := by intro i y; split <;> simp

/-- All sequences of at most d input and output tests. -/
abbrev Sequence (D : Type) (d : ℕ) := Σ k : Fin (d+1), (Fin k.val → D)

def passes (d : ℕ) (f : D → X → Bool) (a : Sequence D d) (x : X) : Bool :=
  decide (∀ j, f (a.2 j) x = true)

def BitTests.weight (T : BitTests X D) (d : ℕ) (a : Sequence D d) : ℂ :=
  (7 / 8 : ℂ) * (↑a.1.val.factorial : ℂ)⁻¹ * ∏ j, T.coeff (a.2 j)

omit [Fintype X] [DecidableEq X] [DecidableEq D] in
theorem BitTests.total_weight (T : BitTests X D) (d : ℕ) (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8) :
    ∑ a, ‖T.weight d a‖ ≤ 1 := by
  let s := ∑ i, ‖T.coeff i‖
  have hs : 0 ≤ s := sum_nonneg fun _ _ => norm_nonneg _
  have ge : (∑ k ∈ range (d+1), s ^ k) ≤ 8 / 7 := by
    have hg := geom_sum_mul s (d+1)
    have hpos := pow_nonneg hs (d+1)
    have hnon := sum_nonneg (s := range (d+1)) (f := fun k => s ^ k) (fun k _ => pow_nonneg hs k)
    nlinarith [show s ≤ 1 / 8 from small]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ k : Fin (d+1), (7 / 8 : ℝ) * s ^ k.val := by
      refine sum_le_sum ?_
      intro k _
      simp only [weight, norm_mul, norm_prod, norm_inv, Complex.norm_natCast, ← mul_sum]
      rw [← Fintype.prod_sum (fun (_ : Fin k.val) (i : D) => ‖T.coeff i‖), prod_const,
        card_univ, Fintype.card_fin]
      have hfac : (1 : ℝ) ≤ k.val.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs _)
      exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hfac)).trans (by norm_num)
    _ = (7 / 8 : ℝ) * ∑ k ∈ range (d+1), s ^ k := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => s ^ j)]
    _ ≤ _ := by linarith

def BitTests.embedding (T : BitTests X D) (d : ℕ) (z : B) :=
  appendWork (flagInit X z) (choices (T.weight d))

def BitTests.oracle (T : BitTests X D) (d : ℕ) (U : Sq (X × B)) :=
  multiplex (weightedTerm U (passes d T.input) (passes d T.output) (T.weight d))

omit [DecidableEq D] in
theorem BitTests.embedding_iso (T : BitTests X D) (d : ℕ) (z : B)
    (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8) : IsIso (T.embedding d z) :=
  appendWork_iso (flagInit_iso z) (choices_len (T.total_weight d small))

theorem BitTests.oracle_iso (T : BitTests X D) (d : ℕ) {U : Sq (X × B)} (hu : IsIso U) :
    IsIso (T.oracle d U) := weighted_iso hu _ _ _

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
private theorem pass_product {d : ℕ} (a : Sequence D d) (f : D → X → Bool) :
    (fun x => if passes d f a x then (1 : ℂ) else 0) =
      fun x => ∏ j, if f (a.2 j) x then (1 : ℂ) else 0 := by
  funext x
  simp [passes, Finset.prod_boole]

/-- The selected terms give the entire truncated Taylor polynomial, including the 7/8 factor. -/
theorem BitTests.oracle_block (T : BitTests X D) (d : ℕ) (z : B) (U : Sq (X × B)) :
    zeroBlock (T.embedding d z) (T.oracle d U) =
      (7 / 8 : ℂ) • ∑ k ∈ range (d+1), term T.asTests.generator (zeroBlock (init X z) U) k := by
  rw [embedding, oracle, weighted_block, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (term T.asTests.generator (zeroBlock (init X z) U)), Finset.smul_sum]
  refine sum_congr rfl ?_
  intro k _
  let A := zeroBlock (init X z) U
  have h : term T.asTests.generator A k.val =
      (↑k.val.factorial : ℂ)⁻¹ • ∑ f : Fin k.val → D, T.asTests.monomial A f := by
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, T.asTests.monomial_sum, term, Matrix.of_apply, mul_assoc]
  rw [h, Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl ?_
  intro f _
  rw [pass_product, pass_product, Tests.monomial, smul_smul, smul_smul]
  simp only [weight, asTests, A, mul_assoc]

/-- Compare the resulting zero block with the full exponential in operator norm. -/
theorem BitTests.oracle_error (T : BitTests X D) (d : ℕ) (z : B) {U : Sq (X × B)}
    (hu : IsIso U) (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8) :
    ‖zeroBlock (T.embedding d z) (T.oracle d U) -
       (7 / 8 : ℂ) • correct T.asTests.generator (zeroBlock (init X z) U)‖ ≤
      2 * (∑ i, ‖T.coeff i‖) ^ (d+1) := by
  rw [oracle_block, ← smul_sub, norm_smul, norm_sub_rev]
  have h : ‖(7 / 8 : ℂ)‖ ≤ 1 := by norm_num
  refine (mul_le_of_le_one_left (norm_nonneg _) h).trans ?_
  exact remainder (zeroBlock_contract (init_iso z) hu) T.asTests.generator_norm
    (sum_nonneg fun _ _ => norm_nonneg _) (small.trans (by norm_num)) d

end UnitaryQFT.Taylor
