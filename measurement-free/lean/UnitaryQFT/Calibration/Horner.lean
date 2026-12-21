import UnitaryQFT.Calibration.RootError
import UnitaryQFT.Inverse.Cutoff

/-! Evaluate the small polynomial at a dyadic point using Horner's
rule. Keeping the exact numerator avoids all intermediate rounding. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}

def horner (a : Poly s) (z : Gaussian) (k : ℕ) : ℕ → ℕ → Gaussian
  | _,0 => Gaussian.ofInt 0
  | i,j+1 =>
    let t := horner a z k (i+1) j
    (t.mul z).add ((Gaussian.ofInt (a i)).scale (k*(j+1)))

theorem horner_val (a : Poly s) (z : Gaussian) (k i n : ℕ) :
    (horner a z k i n).val (k*n) =
      ∑ j ∈ range n, (a (i+j:ℕ):ℂ) * z.val k ^ j := by
  induction n generalizing i with
  | zero => simp [horner,Gaussian.val_ofInt]
  | succ n ih =>
    rw [horner,Gaussian.val_add,sum_range_succ']
    have hv (r : ℤ) (b : ℕ) : ((Gaussian.ofInt r).scale b).val b = r := by
      simpa only [zero_add,Gaussian.val_ofInt,pow_zero,div_one] using
        Gaussian.val_scale (Gaussian.ofInt r) 0 b
    rw [hv,Nat.mul_succ,Gaussian.val_mul,ih,sum_mul,pow_zero,mul_one,Nat.add_zero]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,←pow_succ,show i+1+j = i+(j+1) by omega]

theorem horner_fits {a : Poly s} {z : Gaussian}
    (h : size a ≤ 2^d) (hz : ‖z.val k‖ ≤ 1) (i n : ℕ) (hn : n ≤ 2^s) :
    (horner a z k i n).Fits (k*n+(s+d)) := by
  apply Gaussian.fits_of_norm
  rw [horner_val,pow_add]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^d) ?_).trans ?_)
  · intro j _
    rw [norm_mul,norm_pow]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    rw [Complex.norm_intCast]
    change |((a (i+j:ℕ)):ℝ)| ≤ 2^d
    exact_mod_cast (entry_bound a (i+j:ℕ)).trans h
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

theorem sum_words {R : Type} [AddCommMonoid R] (s : ℕ) (f : Word s → R) :
    ∑ i ∈ range (2^s), f (i:Word s) = ∑ x, f x := by
  apply sum_bij (fun (i : ℕ) _ => (i:Word s))
  · exact fun _ _ => mem_univ _
  · intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val h
  · exact fun x _ => ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
  · exact fun _ _ => rfl

theorem character_pow (x : Word s) : χ (1 : Word s) ^ x.val = χ x := by
  have he (n : ℕ) : χ (1 : Word s) ^ n = χ (n:Word s) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,χ_add]
  rw [he,ZMod.natCast_zmod_val]

def evaluate (a : Poly s) (t : ℕ) : Gaussian :=
  horner a (Root.approximate s t) (Root.bits s t+1) 0 (2^s)

def shift (s t d : ℕ) := (Root.bits s t+1)*2^s + d

noncomputable def polyAt (a : Poly s) (d : ℕ) (z : ℂ) :=
  (∑ x, (a x:ℂ)*z^x.val) / 2^d

theorem evaluate_eq (a : Poly s) (t d : ℕ) :
    (evaluate a t).val (shift s t d) = polyAt a d (Root.point s t) := by
  rw [evaluate,shift,Gaussian.val,pow_add,←div_div,←Gaussian.val,horner_val,
    polyAt,←sum_words]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.zero_add,ZMod.val_natCast_of_lt (mem_range.mp hj)]
  rfl

theorem perturb (a : Poly s) (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖polyAt a d z - eval a d‖ ≤ mass a d * (2^s * ‖z - χ (1:Word s)‖) := by
  rw [polyAt,eval,←sub_div,norm_div,norm_pow,Complex.norm_ofNat,mass,div_mul_eq_mul_div,
    sum_mul,←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  rw [←mul_sub,norm_mul,Complex.norm_intCast,←character_pow x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Inverse.unit_power_difference hz (norm_χ _).le x.val).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast x.val_lt.le) (norm_nonneg _))

theorem estimate (a : Poly s) (hs : 2 ≤ s) (d t : ℕ) :
    ‖(evaluate a t).val (shift s t d) - eval a d‖ ≤ mass a d * (2^s * (1/2^t)) := by
  rw [evaluate_eq]
  refine (perturb a d (Root.contract s t)).trans ?_
  have h : 0 ≤ mass a d := by unfold mass; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Root.accuracy hs t)
    (by positivity)) h

end UnitaryQFT.Preprocessing.Calibration
