import UnitaryQFT.Product.Average
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The two Fourier truncations in Appendix G.  The bounds on each
tail are uniform in the other input.  Projecting onto the first set
can amplify the second error by the cardinality of the first set. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix

abbrev Grid (M : ℕ) (I : Type) := I → ZMod M

variable {M : ℕ} [NeZero M] {I : Type} [Fintype I]

def wave (u x : Grid M I) : ℂ := ZMod.stdAddChar (u ⬝ᵥ x)

theorem wave_add (u x y : Grid M I) :
    wave u (x+y) = wave u x * wave u y := by
  rw [wave,dotProduct_add,AddChar.map_add_eq_mul]
  rfl

theorem wave_swap (u x : Grid M I) : wave u x = wave x u := by
  rw [wave,dotProduct_comm]
  rfl

theorem wave_norm (u x : Grid M I) : ‖wave u x‖ = 1 := by
  simp [wave,ZMod.stdAddChar_apply]

variable [DecidableEq I]

theorem wave_sum (u : Grid M I) :
    (∑ x, wave u x) = if u = 0 then (Fintype.card (Grid M I) : ℂ) else 0 := by
  split_ifs with h
  · subst u
    simp [wave]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let v : Grid M I := Pi.single i 1
  have hn : wave u v ≠ 1 := by
    intro he
    rw [wave,show v = Pi.single i 1 from rfl,dotProduct_single_one,
      ← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at he
    exact hi (ZMod.injective_stdAddChar he)
  have he : wave u v * (∑ x, wave u x) = ∑ x, wave u x := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun x => (wave_add u v x).symm)
  exact (mul_eq_zero.mp (show (wave u v - 1) * (∑ x, wave u x) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

def coeff (f : Grid M I → ℂ) (u : Grid M I) : ℂ :=
  (∑ y, f y * wave u (-y)) / Fintype.card (Grid M I)

def cut (S : Finset (Grid M I)) (f : Grid M I → ℂ) (x : Grid M I) :=
  ∑ u ∈ S, coeff f u * wave u x

theorem inversion (f : Grid M I → ℂ) (x : Grid M I) : cut univ f x = f x := by
  have h (y : Grid M I) :
      ∑ u, f y * wave u (-y) / Fintype.card (Grid M I) * wave u x =
      if y = x then f y else 0 := by
    simp_rw [div_mul_eq_mul_div,mul_assoc,← wave_add, wave_swap _ (-y+x)]
    rw [← sum_div,← mul_sum,wave_sum]
    split_ifs with h₁ h₂ h₂
    · have hp : (Fintype.card (Grid M I) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      exact mul_div_cancel_right₀ _ hp
    · exact (h₂ (neg_add_eq_zero.mp h₁)).elim
    · exact (h₁ (by simp [h₂])).elim
    · simp
  simp only [cut,coeff,sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [h]
  simp

def tail (S : Finset (Grid M I)) (f : Grid M I → ℂ) :=
  ∑ u ∈ univ \ S, ‖coeff f u‖

theorem cut_error (S : Finset (Grid M I)) (f : Grid M I → ℂ) (x : Grid M I) :
    ‖f x - cut S f x‖ ≤ tail S f := by
  have he : cut (univ \ S) f x + cut S f x = f x :=
    (sum_sdiff (subset_univ S)).trans (inversion f x)
  rw [← eq_sub_of_add_eq he]
  simpa only [norm_mul,wave_norm,mul_one] using
    norm_sum_le (univ \ S) (fun u => coeff f u * wave u x)

theorem cut_lip (S : Finset (Grid M I)) {f g : Grid M I → ℂ}
    {δ : ℝ} (h : ∀ a, ‖f a - g a‖ ≤ δ) (x : Grid M I) :
    ‖cut S f x - cut S g x‖ ≤ S.card * δ := by
  rw [cut,cut,← sum_sub_distrib]
  refine Batch.norm_sum_bound _ _ fun u _ => ?_
  rw [← sub_mul,norm_mul,wave_norm,mul_one,coeff,coeff,← sub_div,← sum_sub_distrib,
    norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm δ]
  simpa only [card_univ] using
    Batch.norm_sum_bound univ (fun y => f y * wave u (-y) - g y * wave u (-y))
      (δ := δ) (fun y _ => by dsimp only; rw [← sub_mul,norm_mul,wave_norm,mul_one]; exact h y)

variable (S T : Finset (Grid M I)) (R : Grid M I → Grid M I → ℂ)

def trunc (x y : Grid M I) := cut S (fun a => cut T (R a) y) x

theorem trunc_error {ε η : ℝ} (h : ∀ y, tail S (fun a => R a y) ≤ ε)
    (k : ∀ x, tail T (R x) ≤ η) (x y : Grid M I) :
    ‖R x y - trunc S T R x y‖ ≤ ε + S.card * η := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cut S (fun a => R a y) x) _).trans
    (add_le_add ((cut_error S (fun a => R a y) x).trans (h y)) ?_)
  exact cut_lip _ (fun a => (cut_error T (R a) y).trans (k a)) _

theorem trunc_series (x y : Grid M I) :
    trunc S T R x y = ∑ u ∈ S, ∑ v ∈ T,
      coeff (fun a => coeff (R a) v) u * (wave u x * wave v y) := by
  refine sum_congr rfl fun u _ => ?_
  unfold cut coeff
  simp only [sum_mul,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  ring

end UnitaryQFT.Product
