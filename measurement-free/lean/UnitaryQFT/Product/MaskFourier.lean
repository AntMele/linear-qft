import UnitaryQFT.Product.MaskMoment
import UnitaryQFT.Product.Spectrum

/-! Appendix G. Exact law of the Fourier label of the product of
bit phases and signs. We number the half-angles and sign bits from
the most significant bit, so index j acts on bit m−1−j of a word. -/
noncomputable section
namespace UnitaryQFT.Product.Mask
open LinearQFT Finset Subword
open scoped Real ComplexConjugate

variable {m : ℕ}

def bitPhase (a : ℝ) (e : Bool) : ℂ :=
  phase (-(2*a)) * (if e then -1 else 1)

theorem bitPhase_eq (a : ℝ) (e : Bool) : bitPhase a e = phase (2 * offset a e) := by
  have hp : phase π = -1 := Complex.exp_pi_mul_I
  cases e <;> simp [bitPhase,offset,mul_add,phase_add,show 2*(π/2) = π by ring,hp]

def wordPhase (a : ℕ → ℝ) (e : ℕ → Bool) (x : Word m) :=
  ∏ j : Fin m, if bit x j.rev.val then bitPhase (a j.val) (e j.val) else 1

def single (a : ℕ → ℝ) (e : ℕ → Bool) (t : Word m) :=
  (∑ x : Word m, wordPhase a e x * χ (t * -x)) / Fintype.card (Word m)

theorem neg_character (t x : Word m) :
    χ (t * -x) =
      ∏ j : Fin m, if bit x j.rev.val then phase (-(2 * theta (j.val+1) t.val)) else 1 := by
  have he := gradient t x
  rw [ZMod.natCast_zmod_val] at he
  rw [mul_neg,χ_neg,he,map_prod,← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun j _ => ?_
  change conj (if bit x j.rev.val then fullPhase t j else 1) = _
  rw [full_phase,phase_neg]
  split <;> simp

theorem single_eq (a : ℕ → ℝ) (e : ℕ → Bool) (t : Word m) :
    single a e t = ∏ j : Fin m,
      (phase (-(2 * (theta (j.val+1) t.val - offset (a j.val) (e j.val)))) + 1)/2 := by
  let g (j : Fin m) := phase (-(2 * (theta (j.val+1) t.val - offset (a j.val) (e j.val))))
  let f (i : Fin m) (b : Bool) := if b then g i.rev else 1
  have hx (x : Word m) : wordPhase a e x * χ (t * -x) =
      ∏ i : Fin m, f i (bitsEquiv m x i) := by
    rw [wordPhase,neg_character,← prod_mul_distrib,
      ← Equiv.prod_comp Fin.revPerm (fun i => f i (bitsEquiv m x i))]
    refine prod_congr rfl fun j _ => ?_
    change _ = f j.rev (bit x j.rev.val)
    unfold f
    rw [Fin.rev_rev]
    split
    · rw [bitPhase_eq,← phase_add]
      unfold g
      congr 1
      ring
    simp
  unfold single
  simp_rw [hx]
  rw [Equiv.sum_comp (bitsEquiv m) (fun x => ∏ i, f i (x i)),
    ← Fintype.prod_sum f,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    card_word,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm (fun j => g j + 1)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rfl

theorem single_prob (a : ℕ → ℝ) (e : ℕ → Bool) (t : Word m) :
    ‖single a e t‖^2 = prob a e m t.val := by
  rw [single_eq,norm_prod,← prod_pow,prob,
    ← Fin.prod_univ_eq_prod_range (fun j => Real.cos
      (theta (j+1) t.val - offset (a j) (e j))^2)]
  exact prod_congr rfl fun _ _ => half_phase_norm _

variable {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℕ → ℝ) (e : I → ℕ → Bool)

def signal (x : Grid (2^m) I) := ∏ i, wordPhase (a i) (e i) (x i)

omit [DecidableEq I] in
theorem signal_norm (x : Grid (2^m) I) : ‖signal a e x‖ = 1 := by
  rw [signal,norm_prod]
  refine prod_eq_one fun i _ => ?_
  rw [wordPhase,norm_prod]
  refine prod_eq_one fun j _ => ?_
  split <;> simp [bitPhase_eq]

theorem coeff_eq (t : Grid (2^m) I) :
    coeff (signal a e) t = ∏ i, single (a i) (e i) (t i) := by
  let f (i : I) (x : Word m) := wordPhase (a i) (e i) x * χ (t i * -x)
  have he (x : Grid (2^m) I) : signal a e x * wave t (-x) = ∏ i, f i (x i) := by
    change signal a e x * χ (∑ i, t i * -x i) = _
    rw [signal,χ_sum,← prod_mul_distrib]
  unfold coeff
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp only [single,prod_div_distrib,prod_const,card_univ,Grid,Fintype.card_fun,Nat.cast_pow]
  rfl

theorem coeff_prob (t : Grid (2^m) I) :
    ‖coeff (signal a e) t‖^2 = ∏ i, prob (a i) (e i) m (t i).val := by
  rw [coeff_eq,norm_prod,← prod_pow]
  exact prod_congr rfl fun _ _ => single_prob _ _ _

theorem coeff_total (m : ℕ) :
    ∑ t : Grid (2^m) I, ‖coeff (signal a e) t‖^2 = 1 := by
  simp_rw [coeff_prob]
  rw [← Fintype.prod_sum (fun (i : I) (x : Word m) => prob (a i) (e i) m x.val)]
  refine prod_eq_one fun i _ => ?_
  rw [sum_word_range,← normalized (a i) (e i) m]
  exact sum_congr rfl fun x hx => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx)]

def budget (m : ℕ) := ∑ i, ∑ j ∈ range m, charge (a i j) (e i j) / 15

def intensity (t : Grid (2^m) I) := ∑ i, accumulated m (t i).val

theorem coeff_moment (m : ℕ) :
    ∑ t : Grid (2^m) I, ‖coeff (signal a e) t‖^2 * Real.exp (intensity t / 80) ≤
      Real.exp (budget a e m) := by
  let f (i : I) (x : Word m) :=
    prob (a i) (e i) m x.val * Real.exp (potential m x.val)
  have hn (i : I) (x : Word m) : 0 ≤ f i x :=
    mul_nonneg (prob_nonneg _ _ _ _) (Real.exp_pos _).le
  calc
    _ ≤ ∑ t : Grid (2^m) I, ∏ i, f i (t i) := by
      refine sum_le_sum fun t _ => ?_
      rw [coeff_prob,intensity,sum_div,Real.exp_sum,← prod_mul_distrib]
      refine prod_le_prod (fun i _ =>
        mul_nonneg (prob_nonneg _ _ _ _) (Real.exp_pos _).le) fun i _ => ?_
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _ _ _)
      rw [Real.exp_le_exp,potential]
      exact le_add_of_nonneg_right (by unfold heat;positivity)
    _ ≤ _ := by
      rw [← Fintype.prod_sum f,budget,Real.exp_sum]
      refine prod_le_prod (fun i _ => sum_nonneg fun x _ => hn i x) fun i _ => ?_
      rw [sum_word_range]
      apply le_trans _ (moment (a i) (e i) m)
      refine le_of_eq (sum_congr rfl fun x hx => ?_)
      simp only [f,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx)]

end UnitaryQFT.Product.Mask
