import HexagonV2.Lookup.Compact

/-!
# Cost of compressing sparse requests

The compressor has one word per slot and the rounded slot count is
at most twice the available number of words. A population test
independently rejects an oversized list.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- Use a compressor whose input size is rounded up to a power of
two before appending the address width to the gate count. -/
theorem level_choice (hn : n*(u+1) ≤ 2^u) (hk : 2^k*(u+1)^4 ≤ 2^u) :
    ∃ l : ℕ, k ≤ l ∧ n ≤ 2^l ∧ l ≤ u ∧ 2^l*(u+1) ≤ 2*2^u := by
  let m := max n (2^k)
  let l := Nat.clog 2 m
  have he : m*(u+1) ≤ 2^u := by
    have hh := (Nat.mul_le_mul_left (2^k)
      (Nat.le_self_pow (by decide : 4 ≠ 0) (u+1))).trans hk
    rw [show m = max n (2^k) from rfl,max_mul]
    exact max_le hn hh
  have hp : 0 < m := (by positivity : 0 < 2^k).trans_le (le_max_right _ _)
  have hl : m ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hu : l ≤ u := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < u+1)).trans he)
  have h2 : 2^l ≤ 2*m := by
    by_cases hm : m=1
    · simp [l,hm]
    have hb : 1 < m := by omega
    have hc : 2^l.pred < m := Nat.pow_pred_clog_lt_self (by decide) hb
    have hd : 0 < l := Nat.clog_pos (by decide) hb
    calc
      _ = 2^l.pred*2 := by rw [← pow_succ,show l.pred+1=l from Nat.succ_pred_eq_of_pos hd]
      _ ≤ _ := by omega
  refine ⟨l,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((le_max_right _ _).trans hl),(le_max_left _ _).trans hl,hu,?_⟩
  apply (Nat.mul_le_mul_right _ h2).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 he

theorem limit_population (ht : Tester t) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (hn : n ≤ 2^u) (b : ℕ) :
    Cost (2^u) (u+1) (10+2*t) (fun x : Table A n => decide (population x ≤ b)) := by
  have he := ((Pick.fst Bool A).compute.rows (Fin n)).seq (ht (Fin n) b)
  apply (Cost.of_comp he ?_ ?_).change
  · intro x
    rw [← population_count]
    rfl
  · have hh := Nat.mul_le_mul_left t (by have := Nat.one_le_two_pow (n:=u); omega : n+1 ≤ 2*2^u)
    simp only [Fintype.card_fin,width_bool]
    ring_nf at hh ⊢
    omega
  · have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
    have hh := Nat.mul_le_mul_left t hc
    rw [Fintype.card_fin]
    ring_nf
    omega

namespace PackedReader

variable (D : PackedReader n m k u a b)

theorem width_le : width D.Coins ≤ (a+b)*2^u := by
  rw [width_prod,add_mul]
  exact Nat.add_le_add (D.driver.width_le.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) D.level_le))) D.reader.width_le

theorem packing_cost : Cost (2^u) (u+1) (a*4) D.packing := by
  have hw := ((split_layout (Fin n) Bool (Probe u)).prod (Wiring.refl D.driver.Coins))
  have hi := ((split_layout (Fin m) Bool (Probe u)).symm.prod (Wiring.refl (Bool × D.driver.Coins)))
  have he := ((D.driver.computes (Probe u)).input hw).output hi
  apply Cost.of_comp he
  · rw [mul_assoc a,mul_assoc a,width_prod,width_word,width_bool]
    apply Nat.mul_le_mul_left
    have hh := Nat.mul_le_mul_left (2^D.level) (Nat.add_le_add_right D.level_le 1)
    have hl := D.slots
    rw [add_assoc (u+1),mul_add]
    omega
  · rw [Transport.time,mul_assoc a,width_prod,width_word,width_bool]
    apply Nat.mul_le_mul_left
    have := (round_length (u+1)).2
    have := D.level_le
    omega

theorem inputs (hn : n*(u+1) ≤ 2^u) : width (Queries n u) ≤ 2*2^u := by
  simp only [Queries,width_table,width_prod,width_word,width_bool]
  ring_nf at hn ⊢
  omega

end PackedReader
end HexagonV2.Lookup
