import UnitaryQFT.Shifts.SeedWeight

/-!
The good-character mass bound in Appendix G. The decoder and syndrome
are concrete. The only analytic conditions concern the omitted angles,
the weight cutoff and the truncation width.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Real Classical

def eta (k m : ℕ) (L : ℝ) := (m:ℝ)/(k:ℝ)^5 + tail L

namespace Family
variable {k C m w : ℕ} {R : Type} [Fintype R] [DecidableEq R]
variable (F : Family k C R)

def transcript (e : Planes (Fin k ⊕ R) m) : Planes R m := fun j => F.syndrome (e j)
def guess (s : Planes R m) : Planes (Fin k ⊕ R) m := fun j => F.candidate (s j)

omit [DecidableEq R] in
theorem transcript_guess (s : Planes R m) : F.transcript (F.guess s) = s :=
  funext (fun _ => F.syndrome_candidate _)

def bad (L : ℝ) (e : Planes (Fin k ⊕ R) m) :=
  (∃ j, F.candidate (F.syndrome (e j)) ≠ e j) ∨ L < weight e

omit [DecidableEq R] in
theorem good_iff (L : ℝ) (e : Planes (Fin k ⊕ R) m) :
    ¬F.bad L e ↔ F.guess (F.transcript e) = e ∧ weight e ≤ L := by
  simp [bad,guess,transcript,funext_iff]

variable (a : Fin m → (Fin k ⊕ R) → ℝ)

theorem mask_failure (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : expected a ≤ L/2) :
    (independent (laws a)).prob (F.bad L) ≤ eta k m L := by
  let E := fun e => F.candidate (F.syndrome e) ≠ e
  let P := independent (laws a)
  refine (P.union_two (fun e => ∃ j, E (e j)) (fun e => L < weight e)).trans
    (add_le_add ?_ (weight_tail a hl))
  refine (P.union (fun j e => E (e j))).trans ?_
  have hb (j : Fin m) : P.prob (fun e => E (e j)) ≤ 1/(k:ℝ)^5 := by
    rw [marginal (laws a) j E]
    apply F.syndrome_failure
    intro i
    refine (sign_small (h j i)).trans (le_trans ?_ (transition_threshold hw))
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg π]) (by positivity)
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  simp [div_eq_mul_inv]

def tau (L : ℝ) (s : Planes R m) :=
  if weight (F.guess s) ≤ L then coeff a (F.guess s) else 0

theorem mass_identity (L : ℝ) :
    ∑ s, ‖F.tau a L s‖^2 = 1 - (independent (laws a)).prob (F.bad L) := by
  rw [← Law.prob_not, Law.prob]
  have he (s : Planes R m) : ‖F.tau a L s‖^2 =
      if weight (F.guess s) ≤ L then (independent (laws a)).mass (F.guess s) else 0 := by
    unfold tau
    split <;> simp [coeff_law]
  simp_rw [he]
  rw [← sum_filter]
  let good : Planes (Fin k ⊕ R) m → Prop := fun e => ¬ F.bad L e
  letI : DecidablePred good := fun _ => Classical.propDecidable _
  conv_rhs => rw [← sum_filter good (independent (laws a)).mass]
  refine sum_bij' (fun s _ => F.guess s) (fun e _ => F.transcript e)
    (fun s hs => mem_filter.mpr ⟨mem_univ _, (F.good_iff _ _).mpr
      ⟨by rw [F.transcript_guess], (mem_filter.mp hs).2⟩⟩) ?_
    (fun s _ => F.transcript_guess s)
    (fun e he => ((F.good_iff _ _).mp (mem_filter.mp he).2).1)
    (fun _ _ => rfl)
  intro e he
  obtain ⟨hg,hw⟩ := (F.good_iff _ _).mp (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [hg]; exact hw⟩

theorem good_mass (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2) :
    1 - eta k m L ≤ ∑ s, ‖F.tau a L s‖^2 := by
  rw [F.mass_identity]
  apply sub_le_sub_left
  apply F.mask_failure a hw h
  refine (weight_small _ h).trans (le_trans ?_ hl)
  have hc : Fintype.card (Fin k ⊕ R) ≤ (C+1)*k := by
    rw [Fintype.card_sum,Fintype.card_fin, add_mul,one_mul,add_comm]
    exact Nat.add_le_add_right F.size _
  rw [mul_assoc (m:ℝ) ((C:ℝ)+1)]
  gcongr
  exact_mod_cast hc

end Family
end UnitaryQFT.Seed
