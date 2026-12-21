import UnitaryQFT.Synthesis.Draw

/-! The two bit tests selected by a single uniform index give the truncated
correction. The degree here covers the extra P bits needed by entry_bound. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Taylor
open scoped Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {q r P d m : ℕ}

omit [Fintype D] [DecidableEq D] in
private theorem passes_eq (f : D → Word P → Bool) (x : Word P)
    (j : Sequence D d) :
    (if passes d f j x then (1:ℂ) else 0) = ∏ a, if f (j.2 a) x then (1:ℂ) else 0 := by
  simp [passes, Finset.prod_boole]

omit [DecidableEq D] in
theorem poly_eq (T : ShiftTests P D) (d : ℕ) (i : Shift P) (y x : Word P) :
    poly T d i y x = (7/8:ℂ) * ∑ k ∈ range (d+1),
      (T.atShift i).asTests.generator y x ^ k / k.factorial := by
  let f (j : D) : ℂ := T.coeff j * (if T.output i j y then 1 else 0) *
    (if T.input i j x then 1 else 0)
  have gen : (T.atShift i).asTests.generator y x = ∑ j, f j := rfl
  rw [poly,Fintype.sum_sigma,gen,← Fin.sum_univ_eq_sum_range
    (fun k => (∑ j, f j)^k / (k.factorial:ℂ)),Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h : (∑ j, f j)^k.val = ∑ a : Fin k.val → D, ∏ u, f (a u) := by
    rw [← Fintype.prod_sum (fun (_ : Fin k.val) j => f j)]
    simp
  rw [h,Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [weight,BitTests.weight,ShiftTests.atShift,accept,passes_eq,f,prod_mul_distrib]
  ring

theorem entry_small (even : q/2+q/2 = q) (i : Shift (q*r)) (y x : Word (q*r)) :
    ‖combined (residual q r) i y x‖ ≤ eta q r := by
  let M := perm (Equiv.swap x y)
  let A := applyEntries (combined (residual q r) i) M
  have ha : ‖A‖ ≤ eta q r :=
    (combined_norm even i M).trans (mul_le_of_le_one_right
      (by unfold eta; positivity) (iso_op_le (perm_iso _)))
  have he : ‖(A *ᵥ basis x) y‖ ≤ len (A *ᵥ basis x) := by
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact single_le_sum (f:=fun i => ‖(A *ᵥ basis x) i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
  have hb := (op_norm_iff A ((norm_nonneg _).trans ha)).mpr ha (basis x)
  simpa [A,applyEntries,M,perm,mul_basis] using he.trans hb

theorem poly_error (even : q/2+q/2 = q) (hl : 1 ≤ m) (hr : r ≤ 2^m) (hq : 256*m ≤ q)
    (hd : 3*(q*r) ≤ m*d) (i : Shift (q*r)) (y x : Word (q*r)) :
    ‖poly (residualTests q r) d i y x - correction (residual q r) i y x‖ ≤
      1/(2:ℝ)^(3*(q*r)) := by
  let z := combined (residual q r) i y x
  have he : ‖z‖ ≤ 1 / 2^m := (entry_small even i y x).trans (eta_bound hl hr hq)
  have he' : ‖z‖ ≤ 1/2 := he.trans (one_div_le_one_div_of_le (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl))
  have hs : ‖z‖ / (↑(d+1).succ:ℝ) ≤ 1/2 :=
    (div_le_self (norm_nonneg _) (by norm_cast; omega)).trans he'
  have ee : correction (residual q r) i y x = (7/8:ℂ) * Complex.exp z := rfl
  rw [poly_eq, residual_generator i,ee, ← mul_sub,norm_mul,norm_sub_rev]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(7/8:ℂ)‖ ≤ 1)).trans ?_
  refine (Complex.exp_bound' hs).trans ?_
  have hf : 1 ≤ (↑(d+1).factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hf) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) he _) (by norm_num)).trans ?_
  rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem count_terms (h : q*r ≤ 2^m) (hm : 1 ≤ m) :
    Fintype.card (ResidualIndex q r) ≤ 2^(4*m) := by
  have hc : Fintype.card (PairIndex q r) ≤ (q*r)^2 := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g:=fun _ => q*q) ?_).trans ?_
    · intro i _
      simp only [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul_left q (by unfold omittedWidth; split <;> omega)
    · simp [sq]; nlinarith
  rw [Fintype.card_prod,Fintype.card_fin]
  have h3 : 3 ≤ 2^(2*m) := (by decide : 3 ≤ (2:ℕ)^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul h3 (hc.trans (Nat.pow_le_pow_left h 2))).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem count_sequences (h : q*r ≤ 2^m) (hm : 1 ≤ m) (d : ℕ) :
    Fintype.card (Sequence (ResidualIndex q r) d) ≤ 2^(d+4*m*d) := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum (g:=fun _ => 2^(4*m*d)) ?_).trans ?_
  · intro j _
    rw [Fintype.card_pi_const]
    exact (Nat.pow_le_pow_left (count_terms h hm) j.val).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=d))

end UnitaryQFT.Correction
