import UnitaryQFT.Product.TransferResidual

/-! A concrete power-of-two version of the Appendix G.4 error bound
for the flattened supports used in the fixed-degree circuit. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual Represent
open scoped Classical
variable {M p D n k l t r : ℕ} [NeZero M] [NeZero p] {C : Type} [Fintype C]

def overhead (D : ℕ) := Nat.log 2 (1+24*D^2) + 1

theorem penalty_le (ht : 2*(l + overhead D*k) ≤ t) :
    penalty D k t ≤ 1/(2:ℝ)^l := by
  have he : 1+24*(D:ℝ)^2 ≤ 2^overhead D := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (1+24*D^2)).le
  rw [penalty,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  calc
    _ ≤ (2:ℝ)^l*(2^overhead D)^k := by gcongr
    _ = (2:ℝ)^(l+overhead D*k) := by rw [pow_add,pow_mul]
    _ ≤ ((3/2:ℝ)^2)^(l+overhead D*k) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) ht

theorem half_budget {ε : ℝ} (he : ε ≤ 1/(2:ℝ)^(l+1))
    (ht : 2*((l+1) + overhead D*k) ≤ t) :
    ε + penalty D k t ≤ 1/(2:ℝ)^l := by
  refine (add_le_add he (penalty_le ht)).trans_eq ?_
  rw [pow_succ]
  ring

theorem left_budget (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    (ht : r + 2*((l+1) + overhead D*positions n C) ≤ t)
    {H : Grid (2^(2*p)) (Fin (positions n C)) → Grid (2^(2*p)) (Fin (positions n C)) → ℂ}
    (hm : ∀ Y, ∑ u, ‖coeff (fun X => H X Y) u‖ ≤ 1)
    (h : ∀ Y, tail (Mask.sparse (2*p) _ (dim D) r) (fun X => H X Y) ≤ 1/(2:ℝ)^(l+1))
    (y : Grid M (Fin (positions n C))) :
    tail (support M p D n t C) (fun x => Represent.residual p H x y) ≤ 1/(2:ℝ)^l := by
  refine (left_tail (r:=r) (t:=t-r) hp hD hw
    (fun v hv => in_support v (hv.trans (by omega))) hm h y).trans ?_
  rw [Fintype.card_fin]
  exact half_budget le_rfl (by omega)

theorem right_budget (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    (ht : r + 2*((l+1) + overhead D*positions n C) ≤ t)
    {H : Grid (2^(2*p)) (Fin (positions n C)) → Grid (2^(2*p)) (Fin (positions n C)) → ℂ}
    (hm : ∀ X, ∑ u, ‖coeff (H X) u‖ ≤ 1)
    (h : ∀ X, tail (Mask.sparse (2*p) _ (dim D) r) (H X) ≤ 1/(2:ℝ)^(l+1))
    (x : Grid M (Fin (positions n C))) :
    tail (support M p D n t C) (Represent.residual p H x) ≤ 1/(2:ℝ)^l := by
  refine (right_tail (r:=r) (t:=t-r) hp hD hw
    (fun v hv => in_support v (hv.trans (by omega))) hm h x).trans ?_
  rw [Fintype.card_fin]
  exact half_budget le_rfl (by omega)

end UnitaryQFT.Product.Transfer
