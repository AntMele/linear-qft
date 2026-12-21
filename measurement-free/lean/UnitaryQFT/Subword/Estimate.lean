import UnitaryQFT.Subword.Transition

/-!
# Squared amplitudes of the truncated inverse transform

Index the output bits from the most significant end, so the bit j in
the product below is the paper's bit p−1−j. At that bit the truncated
transform subtracts twice the omitted angle from the full phase.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Matrix Finset
open scoped Real ComplexConjugate

variable {p : ℕ}

def productState (a : Fin p → ℂ) : Ket (Word p) :=
  fun x => sc p * ∏ j, if bit x j.rev.val then a j else 1

def fullPhase (t : Word p) (j : Fin p) : ℂ := χ (t * 2^j.rev.val)

def keptPhase (w : ℕ) (r : Word p) (j : Fin p) : ℂ :=
  fullPhase r j * phase (-(2 * omitted w r.val j 0))

def truncated (p w : ℕ) : Sq (Word p) :=
  Matrix.of fun x r => productState (keptPhase w r) x

theorem fourier_product (x t : Word p) : qft p x t = productState (fullPhase t) x := by
  have he := gradient t x
  rw [ZMod.natCast_zmod_val] at he
  rw [qft_apply, he, productState]
  congr 1
  exact (Equiv.prod_comp Fin.revPerm
    (fun j : Fin p => if bit x j.val then χ (t * 2^j.val) else 1)).symm

theorem full_phase (t : Word p) (j : Fin p) : fullPhase t j = phase (2 * theta (j.val+1) t.val) := by
  rw [fullPhase, Fin.val_rev, χ_high_bit _ _ j.isLt, turn, theta]
  congr 1
  ring

theorem kept_phase (w : ℕ) (r : Word p) (j : Fin p) :
    keptPhase w r j = phase (2 * (theta (j.val+1) r.val - omitted w r.val j 0)) := by
  rw [keptPhase, full_phase, ← phase_add, mul_sub, sub_eq_add_neg]

private theorem column_overlap (a b : Fin p → ℂ) :
    (∑ x, conj (productState a x) * productState b x) =
      ∏ j, (conj (a j)*b j + 1)/2 := by
  let f (i : Fin p) (z : Bool) := if z then conj (a i.rev)*b i.rev else 1
  have hx (x : Word p) : conj (productState a x) * productState b x =
      ((∏ i, f i (bitsEquiv p x i)) / (2:ℂ)^p) := by
    rw [productState, productState, map_mul, conj_sc, mul_mul_mul_comm,
      sc_mul, map_prod, ← prod_mul_distrib, div_eq_mul_inv, mul_comm ((2:ℂ)^p)⁻¹,
      ← Equiv.prod_comp Fin.revPerm (fun i => f i (bitsEquiv p x i))]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    change _ = f j.rev (bit x j.rev.val)
    unfold f
    rw [Fin.rev_rev]
    cases bit x j.rev.val <;> simp
  simp_rw [hx]
  rw [← sum_div, Equiv.sum_comp (bitsEquiv p) (fun x => ∏ i, f i (x i)),
    ← Fintype.prod_sum f, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm (fun j => conj (a j)*b j + 1)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rfl

theorem phase_difference (w : ℕ) (t e : Word p) (j : Fin p) :
    conj (keptPhase w (t+e) j) * fullPhase t j =
      phase (-(2 * (theta (j.val+1) e.val - omitted w t.val j e.val))) := by
  have he : omitted w (t+e).val j 0 = omitted w t.val j e.val := by
    unfold omitted
    rw [add_zero, ZMod.val_add, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by have := j.isLt; omega))]
  have hf : fullPhase (t+e) j = fullPhase t j * fullPhase e j := by
    rw [fullPhase, add_mul, χ_add]; rfl
  have hnorm : conj (fullPhase t j) * fullPhase t j = 1 := by
    rw [Complex.conj_mul', fullPhase, norm_χ]; norm_num
  rw [keptPhase, he, hf, map_mul, map_mul,
      show conj (fullPhase t j) * conj (fullPhase e j) *
        conj (phase (-(2 * omitted w t.val j e.val))) * fullPhase t j =
        (conj (fullPhase t j) * fullPhase t j) * (conj (fullPhase e j) *
          conj (phase (-(2 * omitted w t.val j e.val)))) by ring,
      hnorm, one_mul, full_phase, ← phase_neg, ← phase_neg, ← phase_add]
  congr 1
  ring

theorem half_phase_norm (x : ℝ) : ‖(phase (-(2*x)) + 1)/2‖^2 = Real.cos x ^ 2 := by
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_add, map_one (starRingEnd ℂ), mul_one, phase_re,
    Complex.normSq_eq_norm_sq, norm_phase, Complex.normSq_one, Real.cos_neg, Real.cos_two_mul]
  norm_num
  ring

/-- The fixed-kernel identity of Appendix I for every p, w, t and e. -/
theorem estimate_probability (w : ℕ) (t e : Word p) :
    ‖((truncated p w)ᴴ * qft p) (t+e) t‖^2 = weight w t.val p e.val := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    truncated, Matrix.of_apply, fourier_product]
  rw [column_overlap, norm_prod, ← prod_pow, weight,
    ← Fin.prod_univ_eq_prod_range (fun j => factor w t.val j e.val)]
  refine prod_congr rfl fun i _ => ?_
  rw [phase_difference, half_phase_norm]
  rfl

/-- The transition bound for the actual squared amplitudes. -/
theorem estimate_transitions {w j : ℕ} (hw : 0 < w) (t : Word p) (hj : j < p) :
    (∑ e : Word p, if LinearQFT.transition e j then
      ‖((truncated p w)ᴴ * qft p) (t+e) t‖^2 else 0)
      ≤ 16 * π^2 / 4^w := by
  simp_rw [estimate_probability]
  exact transition_bound hw t hj

private theorem first_difference {a b : Word p} (hab : a ≠ b) :
    ∃ j : Fin p, a.val % 2^j.val = b.val % 2^j.val ∧ bit a j.val ≠ bit b j.val := by
  let s := univ.filter (fun j : Fin p => bit a j.val ≠ bit b j.val)
  have hs : s.Nonempty := by
    by_contra hn
    apply hab
    apply (bitsEquiv p).injective
    funext j
    by_contra h
    exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let j := s.min' hs
  refine ⟨j, ?_, (mem_filter.mp (s.min'_mem hs)).2⟩
  rw [← binary_prefix, ← binary_prefix]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  let l : Fin p := ⟨i, hi'.trans j.isLt⟩
  have he : a.val.testBit i = b.val.testBit i := by
    by_contra h
    have hh : j ≤ l := min'_le s l (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_le_of_gt hi') hh
  rw [digit_if, digit_if, he]

private theorem opposite {w : ℕ} (hw : 0 < w) {a b : Word p} {j : Fin p}
    (eq : a.val % 2^j.val = b.val % 2^j.val) (hne : bit a j.val ≠ bit b j.val) :
    keptPhase w a j = -keptPhase w b j := by
  have hη : omitted w a.val j 0 = omitted w b.val j 0 := by
    have hd : 2^(j.val+1-w) ∣ 2^j.val := pow_dvd_pow _ (by omega)
    unfold omitted
    rw [add_zero, add_zero, ← Nat.mod_mod_of_dvd a.val hd, eq, Nat.mod_mod_of_dvd _ hd]
  have angle (x : Word p) : 2 * (theta (j.val+1) x.val - omitted w x.val j 0) =
      (theta j.val x.val - 2*omitted w x.val j 0) + (if bit x j.val then π else 0) := by
    unfold theta
    rw [mod_digit, digit_if, bit]
    split <;> push_cast <;> rw [pow_succ] <;> field_simp <;> ring
  have phase_pi : phase π = -1 := Complex.exp_pi_mul_I
  have hθ : theta j.val a.val = theta j.val b.val := by rw [theta, eq]; rfl
  rw [kept_phase, kept_phase, angle, angle, hθ, hη, phase_add, phase_add]
  cases ha : bit a j.val <;> cases hb : bit b j.val <;> simp [ha, hb, phase_pi] at hne ⊢

theorem truncated_gram (p : ℕ) {w : ℕ} (hw : 0 < w) :
    (truncated p w)ᴴ * truncated p w = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    truncated, Matrix.of_apply, column_overlap, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    refine prod_eq_one fun i _ => ?_
    rw [Complex.conj_mul', kept_phase, norm_phase]
    norm_num
  rw [if_neg hab]
  obtain ⟨j,he,hn⟩ := first_difference hab
  refine prod_eq_zero (mem_univ j) ?_
  rw [opposite hw he hn, map_neg, neg_mul, Complex.conj_mul', kept_phase, norm_phase]
  norm_num

theorem estimate_iso (p : ℕ) {w : ℕ} (hw : 0 < w) :
    IsIso ((truncated p w)ᴴ * qft p) :=
  (isIso_gram _ (by rw [Matrix.conjTranspose_conjTranspose]
                    exact Matrix.mul_eq_one_comm.mp (truncated_gram p hw))).mul (qft_iso p)

end UnitaryQFT.Subword
