import HexagonV2.PassCost.Budget

/-!
# Product phases on a full batch

Both the implementation and error estimate below are for the same
device. The inverse seed is used only on individual words.
-/

noncomputable section
namespace HexagonV2.PassCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

open HexagonV2.CheckCost HexagonV2.Boost
variable {A R W X : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype R] [DecidableEq R] [Reg R] [Fintype W] [DecidableEq W] [Reg W]
  [Fintype X] [DecidableEq X] [Reg X] {n l u v w : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Simulation

theorem precision_budget (hq : 0 < q) (hk : 0 < k) (hr : r ≤ 8*q*k) :
    2*(2*r+7)+7 ≤ 53*(k*q) := by
  have hm : 1 ≤ k*q := Nat.mul_pos hk hq
  rw [mul_assoc,mul_comm q k] at hr
  omega

theorem product_phases :
    ∃ c : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r : ℕ), 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q →
      r ≤ 8*q*Fintype.card I →
      ∃ p : Ingredients I s, Realized (batchPhase p r) (c*(Fintype.card I*q)) (c*q) ∧
        (batchPhase p r).implements (productPhase I s) (1/2^r) ∧
        Process.diamond (batchPhase p r).channel (Process.single (productPhase I s)) ≤ 2*(1/2^r) := by
  obtain ⟨C,h⟩ := short_ingredients
  obtain ⟨c,hc⟩ := batchPhase_cost C 53
  refine ⟨c,?_⟩
  intro I _ _ _ q s r hs hq hn hr
  obtain ⟨p,hp,_,ha⟩ := h I q s r hs hq hn hr
  have hq' : 0 < q := by omega
  have hh := precision_budget hq' Fintype.card_pos hr
  have ht := ha r (by omega)
  exact ⟨p,hc p hp hq hq' Fintype.card_pos hn (by omega),ht,Device.diamond ht⟩

end HexagonV2.PassCost
