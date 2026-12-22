import HexagonV2.Lookup.DrawCost
import HexagonV2.Lookup.Judge

/-!
# Checking a sort

At most quadratically many layers in the address width are needed.
Their checks and the subset trees for their descriptions run in
parallel. The set of specified bits depends only on the occupied
input positions.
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

theorem prepare_cost (c r : ℕ) :
    ∃ d : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {k u : ℕ}
      (G : Guess A (2^k) u c) (ls : Layers A (2^k) (r*(u+1))),
      width A ≤ u → k ≤ u → ls.length ≤ (u+1)^2 →
      Cost (scope ls.length (2^k) u) (u+1) d (audit G ls) := by
  obtain ⟨v,hv⟩ := judge_cost c r
  obtain ⟨w,hw⟩ := mux_cost
  obtain ⟨t,ht⟩ := threshold_cost
  refine ⟨?d,fun A _ _ _ k u G ls ha hk hl => ?_⟩
  swap
  have hn : 0 < 2^k := by positivity
  have hs := scope_scale hl hk
  let W := Trial G ls.length
  have hu := scope_slots (2^k) ls.length u
  have hx : Cost (scope ls.length (2^k) u) (u+1) (w+30) (trim (A:=A) (n:=2^k)) := by
    refine Cost.of_comp (trim_cost hw A (2^k)) ?_ ?_
    · rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.add_le_add_right ha 1)).trans hu)
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ((round_length _).2.trans ha) _)
  have hy : Cost (scope ls.length (2^k) u) (u+1) (2*(t+30)) (busy (A:=A) (n:=2^k)) := by
    have hq : Nat.clog 2 (2^k) ≤ u := (Nat.clog_le_iff_le_pow
      (by decide : 1 < 2)).mpr (Nat.pow_le_pow_right (by decide) hk)
    have h2 := (Nat.le_mul_of_pos_right _ (by omega : 0 < u+1)).trans hu
    refine Cost.of_comp (busy_cost ht A _) ?_ ?_
    · rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  have htrial := Cost.copy hs (trial_width G ls.length)
  have hrep := (hy.tensor htrial).seq (expand_cost G hn hs)
  exact ((hx.onFirst W).fork hrep).seq (hv A G ls hn ha hs)

theorem sorting (K : ℕ) : ∃ c : ℕ, Sorting K c := by
  obtain ⟨c,hc⟩ := guesses
  obtain ⟨r,hr⟩ := network K
  obtain ⟨d,hd⟩ := prepare_cost c r
  refine ⟨2*(c+d),fun A _ _ _ k u q f hk ha hq hf => ?_⟩
  obtain ⟨G⟩ := hc A hk ha
  obtain ⟨ls,hl,ho⟩ := hr A (k:=k) f ha hq hf
  have hm := hl.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2)
  refine ⟨⟨Trial G ls.length,fun x => execute ls (trim x),pins G ls,transcript G ls,
    audit G ls, fun x => execute_perm ls _,fun x => ho _,?_,?_,pins_fixed G ls,?_,
    audit_valid G ls,audit_complete G ls⟩⟩
  · apply (trial_width G ls.length).trans
    apply (Nat.mul_le_mul_left c (scope_bound hm _)).trans
    ring_nf
    omega
  · intro x
    apply (pins_price G ls x).trans
    apply (Nat.mul_le_mul_left c (scope_bound hm _)).trans
    ring_nf
    omega
  · apply (hd A G ls ha hk hm).comp.mono
    · apply (Nat.mul_le_mul_left d (scope_bound hm _)).trans
      ring_nf
      omega
    · exact Nat.mul_le_mul_right _ (by omega)

end HexagonV2.Lookup
