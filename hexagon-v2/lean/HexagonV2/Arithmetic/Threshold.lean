import HexagonV2.Arithmetic.Tree
import HexagonV2.Arithmetic.Compare
import HexagonV2.Checks.Threshold

/-!
# A threshold test on any number of flags
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem count_eq (x : I → Bool) : count x = ones x := by
  unfold count ones
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases x i <;> rfl

theorem pad {m : ℕ} (hm : Fintype.card I ≤ m) :
    ∃ f : (I → Bool) → (Fin m → Bool), Computes f (10*m) 9 ∧ ∀ x, ones (f x) = count x := by
  let J := Fin (m-Fintype.card I)
  let e : (I ⊕ J) ≃ Fin m := Fintype.equivOfCardEq (by simp [J,hm])
  have hw := (split_sum I J Bool).symm.trans (turn_layout e Bool)
  have hc := ((Computes.copy (I → Bool)).fork (Computes.zero _ (J → Bool))).output hw
  refine ⟨_,hc.mono (by simp [J]; omega) (by omega),?_⟩
  intro x
  rw [count_eq]
  let v : I ⊕ J → Bool := Sum.elim x (zeros (J → Bool))
  change ones (fun i => v (e.symm i)) = _
  rw [ones,Fintype.sum_equiv e.symm (fun i => (v (e.symm i)).toNat)
    (fun i => (v i).toNat) (fun _ => rfl),Fintype.sum_sum_type]
  simp [v,ones]

theorem total_read (x : Saved s) (h : total x < 2^s) : (value x).val = total x := by
  have he : value x = (total x : Word s) := by simp [total,value]
  rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt h]

theorem raw_threshold {C : ℕ} (hc : ∀ s, Computes (plus (s:=s)) (s*C) C)
    (hk : Fintype.card I ≤ 2^k) (t : ℕ) :
    Computes (fun x : I → Bool => decide (count x ≤ t))
      (10*2^k+nodes k*(C+40)+(406*(k+1)+10)+480*(k+2))
      (9+(k+1)*(C+40)+(378*(k+1)+27)+480*(k+2)) := by
  obtain ⟨f,hf,ef⟩ := pad hk
  obtain ⟨r,hr,er⟩ := tree hc k
  apply ((((hf.seq hr).seq (read_cost (k+1))).seq (compare_cost (k+1) t))).change
  intro x
  have he : total (r (f x)) < 2^(k+1) := by
    rw [er]
    exact (ones_bound (f x)).trans_lt (by rw [Fintype.card_fin]; gcongr <;> omega)
  rw [total_read _ he,er,ef]

theorem round_length (u : ℕ) : 2^Nat.clog 2 u ≤ 2*(u+1) ∧ Nat.clog 2 u ≤ u := by
  refine ⟨?_,(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le⟩
  by_cases hu : 1 < u
  · have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hu
    have hp := Nat.clog_pos (by decide : 1 < 2) hu
    rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
    omega
  · have hh : Nat.clog 2 u ≤ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by simp; omega)
    rw [show Nat.clog 2 u = 0 by omega,pow_zero]
    omega

theorem threshold_cost :
    ∃ c : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (t : ℕ),
      Computes (fun x : I → Bool => decide (count x ≤ t))
        (c*(Fintype.card I+1)) (c*(Nat.clog 2 (Fintype.card I)+1)) := by
  obtain ⟨C,hC⟩ := plus_cost
  refine ⟨8*(C+40)+2000,?_⟩
  intro I _ _ t
  let u := Fintype.card I
  let k := Nat.clog 2 u
  have hk : u ≤ 2^k := Nat.le_pow_clog (by decide) u
  have hh : nodes k ≤ 8*(u+1) := by
    have h : 2^k ≤ 2*(u+1) := (round_length u).1
    unfold nodes
    omega
  have hl : k ≤ u := (round_length u).2
  have hw := Nat.mul_le_mul_right (C+40) hh
  have he : 2^k ≤ 2*(u+1) := (round_length u).1
  apply (raw_threshold (I:=I) hC hk t).mono
  · change _ ≤ (8*(C+40)+2000)*(u+1)
    ring_nf at hw ⊢
    omega
  · change _ ≤ (8*(C+40)+2000)*(k+1)
    ring_nf
    omega

end HexagonV2.Arithmetic
