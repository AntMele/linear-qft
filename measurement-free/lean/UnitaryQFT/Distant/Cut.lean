import UnitaryQFT.Distant.Enlarge

/-! The circuit rejects arbitrarily many distant requests before it reads the input. Their total absolute contribution is exponentially small, including all choices of the other multiplicities. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


noncomputable section

def kept (p : ℕ) (X Y : Streams) (x : Counts p) :=
  if fits x then rounded (base p X Y) x else 0
def sumKept (p : ℕ) (X Y : Streams) := 1 + ∑ x, kept p X Y x

theorem norm_coefficient (hp : 2 ≤ p) (x : Counts p) : ‖Grouped.coefficient x‖ ≤ 1 := by
  rw [Grouped.coefficient,Quotients.numerator,norm_mul,norm_pow,norm_prod]
  apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (scale_le _)) (by positivity)
  refine prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (Quotients.norm_coefficient (by omega : 1 ≤ p)
    (j.isLt.trans_le (Sampling.budget hp).limit))

theorem omitted (hp : 2 ≤ p) (X Y : Streams) (x : Counts p) :
    ‖kept p X Y x - rounded (base p X Y) x‖ * (2:ℝ)^Quotients.limit p ≤
       ‖weight (larger p X Y) x‖ := by
  rw [kept]
  split
  · rw [sub_self,norm_zero,zero_mul];exact norm_nonneg _
  · next hf =>
    rw [zero_sub,norm_neg,rounded]
    split
    · by_cases hx : padded x
      · have ho : globalSlots p < far x := lt_of_not_ge
          (fun ht => hf ((fits_iff x).mpr ⟨hx,ht⟩))
        rw [norm_mul,mul_comm _ ((2:ℝ)^Quotients.limit p),enlarge]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (fee ho))
          (mul_le_of_le_one_right (norm_nonneg _) (norm_coefficient hp x))
          (by positivity) (by positivity)
      · rw [weight_vanish X Y hx,zero_mul,norm_zero,zero_mul];exact norm_nonneg _
    · rw [norm_zero,zero_mul];exact norm_nonneg _

theorem gap (h : Aligned.Ready c p) (X Y : Streams) :
    ‖sumKept p X Y - approximate p (base p X Y)‖ ≤ 2/(2:ℝ)^Quotients.limit p := by
  have hp := h.blocks.positive
  rw [sumKept,approximate,add_sub_add_left_eq_sub,←sum_sub_distrib,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (2:ℝ)^Quotients.limit p)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum (fun x _ => omitted hp X Y x)).trans
    (Grouped.total hp h.counts.strict.le (small hp X Y))

attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff
theorem verified (h : Aligned.Ready c p)
    (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (a : Shift (q*r)) (x y : Word (q*r)) :
    ‖sumKept p (input a x) (outputBits a y) -
      Complex.exp (Taylor.combined (residual q r) a y x)‖ ≤ 3/(2:ℝ)^(16*2^p) := by
  have he : 16*2^p ≤ Quotients.limit p := by rw [Quotients.limit,pow_add];omega
  subst q
  have ht := gap h (input a x) (outputBits a y)
  unfold base at ht
  have hu := Grouped.verified h hp rfl a x y
  refine (norm_sub_le_norm_sub_add_norm_sub _ (approximate p (arguments p (Dyadic.wordWidth p) (input a x) (outputBits a y))) _).trans ((add_le_add ht hu).trans ?_)
  have hh : (2:ℝ)/2^Quotients.limit p ≤ 2/2^(16*2^p) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  refine (add_le_add hh le_rfl).trans ?_
  exact le_of_eq (by ring)
end

end Distant

end UnitaryQFT.Preprocessing.Wired
