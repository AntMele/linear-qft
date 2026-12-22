import UnitaryQFT.Payment.Counters
import UnitaryQFT.Quotients.Generate

/-! For accepted multiplicities, the second list counts the denominator factors. In particular its diagonal amplitude has norm at most one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

abbrev Denoms (p : ℕ) := ListOf (Select.slots p) p
abbrev Choices (p : ℕ) := Multiplicity.Coins (Aligned.groupsOf p) (Select.slots p) p

theorem canonical (h : Aligned.Ready c p) (u : Choices p)
    (hu : passed h.counts.groups u = true) :
    0 < degree (proposal u).1 ∧ degree (proposal u).1 ≤ Select.slots p ∧
    (proposal u).2 = correct (Select.slots p) (proposal u).1 := by
  simp only [Multiplicity.passed,Bool.and_eq_true] at hu
  obtain ⟨⟨_,he⟩,hv⟩ := hu
  obtain ⟨hp,hk⟩ := (of_decide_eq_true he : 0 < degree (sample u.1) ∧ degree (sample u.1) ≤ Select.slots p)
  refine ⟨hp,hk,?_⟩
  have hc := (draw_iff h.counts.groups (covers (Select.slots p)) h.counts.strict hk u.2).mp hv
  change truncate (degree (sample u.1)) u.2 = correct (Select.slots p) (sample u.1)
  funext j
  unfold truncate
  split
  next hj => exact congrFun hc (⟨j.val,hj⟩ : Fin (degree (sample u.1)))
  next hj => exact (correct_zero _ _ (not_lt.mp hj)).symm

theorem expression_norm (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p) :
    ‖Quotients.expression c (correct (Select.slots p) x)‖ ≤ 1 := by
  rw [Quotients.reduce c h.counts.strict hx,norm_div,norm_pow,Complex.norm_ofNat,
    div_le_iff₀ (by positivity),one_mul]
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  rw [Quotients.numerator,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (Quotients.norm_coefficient (le_trans (by decide) h.large)
    (j.isLt.trans_le h.counts.size.limit))

end Payment

end UnitaryQFT.Preprocessing.Wired
