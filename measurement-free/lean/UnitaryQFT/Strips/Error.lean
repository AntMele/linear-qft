import UnitaryQFT.Strips.Batch
import UnitaryQFT.Inner.Estimates

/-! Total error for the batch. The estimate includes truncation and the error in the dyadic root used for every row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

open Filter

theorem perturb {I : Type} {δ : ℝ} (f g : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ = 1)
    (he : ∀ i, ‖f i - g i‖ ≤ δ) (u : Finset I) :
    ‖(∏ i ∈ u, f i) - ∏ i ∈ u, g i‖ ≤ u.card * δ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,
      add_comm _ δ]
    exact Inner.close_prod (hf i) (by simp [norm_prod,hg]) (he i) ih

theorem error_bound (q : Ready p k h b d) (hm : m ≤ 2^p) {f : Fin m → ℕ}
    (hf : ∀ i, f i ≤ 2^k) :
    ‖clipped p k h b d f - ideal k h f‖ ≤
      (2:ℝ)^6*(2^p)^3*Correction.tol 1 p := by
  have he := perturb (fun i => target p k h b (f i)) (fun i => χ (f i:Word (k+h)))
    (fun i => target_norm q (hf i)) (fun _ => norm_χ _) (fun i => target_error q (hf i)) univ
  rw [card_univ,Fintype.card_fin] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (discarded q hm hf) he).trans ?_)
  have ha : (m:ℝ) ≤ 2^p := by exact_mod_cast hm
  have hb : (1:ℝ) ≤ (2^p)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rw [Correction.tol,Nat.div_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (by positivity))).trans ?_
  field_simp
  linarith

theorem uniform :
    ∀ᶠ p in atTop, ∀ {k h b d m : ℕ}, Ready p k h b d → m ≤ 2^p →
      ∀ f : Fin m → ℕ, (∀ i, f i ≤ 2^k) →
        ‖clipped p k h b d f - ideal k h f‖ ≤ Correction.tol 2 p := by
  filter_upwards [Correction.absorb 1 6 3 (by decide)] with p hp _ _ _ _ _ q hm f hf
  exact (error_bound q hm hf).trans hp

end

end Strips

end UnitaryQFT.Preprocessing.Wired
