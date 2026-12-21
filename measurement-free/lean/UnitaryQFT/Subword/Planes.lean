import UnitaryQFT.Subword.Estimate
import LinearQFT.Probability.Finite

/-!
# Using the common decoding event in Appendix I

The estimates are independent for distinct words, but their distributions
may differ. The union bound is applied to the original error planes.
It does not require independence between bit positions of one label.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Matrix Finset
open scoped Real Classical

variable {p w : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def estimateLaw (hw : 0 < w) (t : Word p) : Law (Word p) where
  mass e := ‖((truncated p w)ᴴ * qft p) (t+e) t‖^2
  nonneg e := sq_nonneg _
  total := by
    simp_rw [estimate_probability]
    rw [sum_word_range]
    refine Eq.trans ?_ (normalized hw t.val p)
    refine sum_congr rfl fun e he => ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp he), mul_one]

def independent {A : Type} [Fintype A] (P : I → Law A) : Law (I → A) where
  mass e := ∏ i, (P i).mass (e i)
  nonneg _ := prod_nonneg fun _ _ => Law.nonneg _ _
  total := by
    rw [← Fintype.prod_sum (fun i a => (P i).mass a)]
    simp [Law.total]

def flips (hw : 0 < w) (t : Word p) (j : Fin p) : Law Bool where
  mass b := (estimateLaw hw t).prob (fun e => LinearQFT.transition e j = b)
  nonneg _ := Law.prob_nonneg _ _
  total := by
    rw [Fintype.sum_bool, Law.prob, Law.prob, ← sum_add_distrib, ← (estimateLaw hw t).total]
    refine sum_congr rfl fun e _ => ?_
    cases LinearQFT.transition e j <;> simp

theorem flip_bound (hw : 0 < w) (t : Word p) (j : Fin p) :
    (flips hw t j).mass true ≤ 16 * π^2 / 4^w := by
  simpa only [flips, estimateLaw, Law.prob] using estimate_transitions hw t j.isLt

def plane (j : Fin p) (e : I → Word p) : I → Bool := fun i => LinearQFT.transition (e i) j

theorem plane_mass (hw : 0 < w) (t : I → Word p) (j : Fin p) (b : I → Bool) :
    (independent (fun i => estimateLaw hw (t i))).prob (fun e => plane j e = b) =
      (independent (fun i => flips hw (t i) j)).mass b := by
  conv_rhs =>
    simp only [independent, flips, Law.prob]
    rw [Fintype.prod_sum]
  rw [Law.prob]
  refine sum_congr rfl fun e _ => ?_
  simp only [independent, plane, funext_iff]
  split
  next h => exact prod_congr rfl fun i _ => (if_pos (h i)).symm
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem plane_prob (hw : 0 < w) (t : I → Word p) (j : Fin p) (bad : (I → Bool) → Prop) :
    (independent (fun i => estimateLaw hw (t i))).prob (fun e => bad (plane j e)) =
      (independent (fun i => flips hw (t i) j)).prob bad := by
  conv_rhs => rw [Law.prob]
  simp_rw [← plane_mass hw t j]
  unfold Law.prob
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem (plane j e) (mem_univ _) _]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

/-- Hypothesis on the binary decoder in Lemma F.1. The error pattern
must work simultaneously for all messages. -/
def commonFailure {k : ℕ} (encode : Bits k → I → Bool) (decode : (I → Bool) → Bits k)
    (b : I → Bool) : Prop :=
  ∃ x, decode (fun i => encode x i ^^ b i) ≠ x

theorem any_plane_failure {k : ℕ} (hw : 0 < w) (t : I → Word p)
    (small : 16 * π^2 / 4^w ≤ 1 / 2^48)
    (encode : Bits k → I → Bool) (decode : (I → Bool) → Bits k)
    (code : ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure encode decode) ≤ 1 / (k:ℝ)^5) :
    (independent (fun i => estimateLaw hw (t i))).prob
      (fun e => ∃ j, commonFailure encode decode (plane j e)) ≤ (p:ℝ) / (k:ℝ)^5 := by
  let E (j : Fin p) (e : I → Word p) := commonFailure encode decode (plane j e)
  refine ((independent (fun i => estimateLaw hw (t i))).union E).trans ?_
  have h (j : Fin p) :
      (independent (fun i => estimateLaw hw (t i))).prob (E j) ≤ 1 / (k:ℝ)^5 := by
    unfold E
    rw [plane_prob]
    exact code _ (fun i => (flip_bound hw (t i) j).trans small)
  refine (sum_le_sum (fun j _ => h j)).trans_eq ?_
  simp [div_eq_mul_inv]

end UnitaryQFT.Subword
