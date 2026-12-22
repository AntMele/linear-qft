import HexagonV2.Lookup.Counts
import HexagonV2.Arithmetic.Total

/-!
# Testing support and total multiplicity

Widening the multiplicity words by the address width makes the sum
exact even on rejected guesses. The comparison therefore cannot be
fooled by an overflow.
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

theorem Scale.count (q : ℕ) : Scale (2^q*(q+1)) (q+1) := by
  refine ⟨by positivity,by omega,?_⟩
  apply (Nat.mul_le_mul_left _ (show q+1 ≤ 2^q from Nat.lt_two_pow_self)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exact_total (v : Sizes q) :
    (∑ i, widen (q+(q+1)) (v i)).val = Transport.total v := by
  have ht : Transport.total v < 2^(q+(q+1)) := by
    calc
      _ < ∑ _ : Fin (2^q), 2^(q+1) := by
        apply sum_lt_sum (fun i _ => (ZMod.val_lt (v i)).le)
        exact ⟨⟨0,by positivity⟩,mem_univ _,ZMod.val_lt _⟩
      _ = _ := by simp [pow_add]
  unfold widen
  rw [← Nat.cast_sum,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ht

theorem limit_cost :
    ∃ c : ℕ, ∀ q : ℕ, Cost (2^q*(q+1)) (q+1) c
      (fun v : Sizes q => decide (Transport.total v ≤ 2^q)) := by
  obtain ⟨c,hc⟩ := Arithmetic.total_cost
  obtain ⟨t,ht⟩ := ge_cost
  refine ⟨4*c+2*t+50,fun q => ?_⟩
  have ha := (pick_widen (q+(q+1)) (q+1)).compute.rows (Fin (2^q))
  have hs := ha.seq (hc (2^q) (q+(q+1)))
  have hb := (hs.seq (ht (q+(q+1)) (2^q+1))).seq negate
  apply (Cost.of_comp hb ?_ ?_).change
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp [exact_total]
    omega
  · have hp : 0 < 2^q := by positivity
    have hu := Nat.mul_le_mul_left c (Nat.mul_le_mul_right (q+1) hp)
    have hv := Nat.mul_le_mul_left t (Nat.mul_le_mul_right (q+1) hp)
    simp only [Fintype.card_fin,width_word]
    ring_nf at hu hv ⊢
    omega
  · have hu : Nat.clog 2 (2^q) ≤ q :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
    have hv := (round_length (q+(q+1))).2
    have he := Nat.mul_le_mul_left c hu
    have hf := Nat.mul_le_mul_left t hv
    ring_nf at he hf ⊢
    omega

theorem amounts_cost (q : ℕ) : Cost (2^q*(q+1)) (q+1) 10
    (amounts (n:=2^q) (p:=q+1)) := by
  apply Cost.of_comp ((Pick.snd Bool (Word (q+1))).compute.rows (Fin (2^q)))
  · rw [Fintype.card_fin,width_word,mul_left_comm]
  · omega

theorem identify_cost (ht : Tester t) (q : ℕ) :
    Cost (2^q*(q+1)) (q+1) (2*t+60) (identify (n:=2^q) (p:=q+1)) := by
  have he := ((marked_cost ht (Word (q+1))).fork (Computes.copy (Word (q+1)))).rows (Fin (2^q))
  apply (Cost.of_comp he ?_ ?_).change
  · intro x
    funext i
    simp [identify]
  · simp only [Fintype.card_fin,width_word]
    rw [mul_left_comm (2*t+60)]
    apply Nat.mul_le_mul_left
    ring_nf
    omega
  · rw [width_word]
    have hu := (round_length (q+1)).2
    have hv := Nat.mul_le_mul_left t hu
    ring_nf at hu hv ⊢
    omega

theorem freq_width (q : ℕ) : width (Frequencies q) ≤ 2*(2^q*(q+1)) := by
  rw [width_table,width_word]
  ring_nf
  omega

theorem countOK_cost :
    ∃ c : ℕ, ∀ q : ℕ, Cost (2^q*(q+1)) (q+1) c (countOK (q:=q)) := by
  obtain ⟨t,ht⟩ := threshold_cost
  obtain ⟨k,hk⟩ := limit_cost
  obtain ⟨a,ha⟩ := Local.combine
  refine ⟨?c,fun q => ?_⟩
  swap
  have hs := Scale.count q
  have hm := amounts_cost q
  have hw := freq_width q
  have he := ((hm.seq (identify_cost ht q)).fork (Cost.copy hs hw)).seq (Cost.eq hs ht hw)
  exact (he.fork (hm.seq (hk q))).seq (Cost.single hs ha)

end HexagonV2.Lookup
