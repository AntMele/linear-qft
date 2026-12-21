import UnitaryQFT.Product.TicketExponent
import UnitaryQFT.Product.DigitWeight

/-! Add the exponents of the two digit arrays and subtract the cost of
choosing their active entries. Repeated addition of the degree has
quadratic cost in its width, bounded by a constant times s. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {s q : ℕ}

abbrev ChargeInput (s q : ℕ) :=
  Word (logSize s) × Word (2*logSize s+6) × Digits s (degree s q)

def chargePower (v : ChargeInput s q) : ℕ :=
  v.2.1.val + digitPower v.1.val v.2.2 - 2*v.1.val*(logSize s+6)

private def chargeEntry (v : ChargeInput s q) (i : Positions s q) : ℕ :=
  if i.val < v.1.val then (v.2.2.1 i).val + (v.2.2.2 i).val + 2 else 0

private theorem entryBound (v : ChargeInput s q) (i : Positions s q) :
    (v.2.2.1 i).val + (v.2.2.2 i).val + 2 ≤ 128*2^logSize s := by
  have ha := ZMod.val_lt (v.2.2.1 i)
  have hb := ZMod.val_lt (v.2.2.2 i)
  have hc : 2^(logSize s+6) = 2^logSize s*64 := pow_add _ _ _
  omega

private theorem powerBound (v : ChargeInput s q) :
    v.2.1.val + digitPower v.1.val v.2.2 < 2^(2*logSize s+12) := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hd : degree s q ≤ 2*2^logSize s :=
    (Nat.div_le_self (4*s) q).trans (by omega)
  have hs : digitPower v.1.val v.2.2 ≤ (2*2^logSize s) * (128*2^logSize s) := by
    refine le_trans (sum_le_sum (g:=fun _ => 128*2^logSize s) ?_) ?_
    · intro i _
      split
      · exact entryBound v i
      · omega
    · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hd
  have hp := ZMod.val_lt v.2.1
  have ha : 2^(2*logSize s+6) = (2^logSize s)^2*64 := by
    rw [pow_add,mul_comm 2 (logSize s),pow_mul]; rfl
  conv_rhs => rw [pow_add,mul_comm 2 (logSize s),pow_mul]
  nlinarith only [hp,ha,hs,sq_nonneg (2^logSize s : ℕ)]

private theorem scaleBound (v : ChargeInput s q) :
    (2*(logSize s+6))*v.1.val < 2^(2*logSize s+12) := by
  have hl := Nat.lt_two_pow_self (n:=logSize s)
  have hv := ZMod.val_lt v.1
  have hb := Nat.mul_le_mul (show 2*(logSize s+6) ≤ 14*2^logSize s by omega) hv.le
  conv_rhs => rw [pow_add,mul_comm 2 (logSize s),pow_mul]
  nlinarith only [hb,show 0 < (2^logSize s:ℕ)^2 by positivity]

private theorem labelBound {l : ℕ} (h : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l,h using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2]
    nlinarith

private theorem totalBound (hs : 1 ≤ s) (hl : 4 ≤ logSize s) :
    2*(logSize s+6)*addBudget (2*logSize s+12) ≤ 1000000*s := by
  have hc : 2^logSize s ≤ 4*s := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds hs).2.1).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))
  unfold addBudget
  nlinarith [labelBound hl]

private theorem entryCore {X : Type} [Reg X] {t l d : ℕ}
    {deg : X → Word t} {a b : X → Word l}
    (hdeg : Projection deg) (ha : Projection a) (hb : Projection b) (i : ℕ) :
    Computes (fun x => ((if i < (deg x).val then (a x).val + (b x).val + 2 else 0 : ℕ) : Word d))
      (282*t+289+(addBudget d+addBudget d)+d*180) := by
  have ht := (Computes.threshold t (i+1)).pre hdeg
  have hw := Projection.widen l d
  have hh := (Computes.proj (hw.comp ha)).plusWords (Computes.proj (hw.comp hb))
  have hc := hh.plusWords (Computes.proj (Projection.const (2 : Word d)))
  have he : (fun x => ((if i < (deg x).val then (a x).val + (b x).val + 2 else 0 : ℕ) : Word d)) =
      fun x => if decide (i+1 ≤ (deg x).val) then
        ((a x).val : Word d) + (b x).val + 2 else 0 := by
    funext x
    by_cases h : i < (deg x).val
    · rw [if_pos h,if_pos (decide_eq_true (show i+1 ≤ (deg x).val from h))]
      simp only [Nat.cast_add,Nat.cast_ofNat]
    · rw [if_neg h,if_neg (by simp only [decide_eq_true_eq]; exact h),Nat.cast_zero]
  rw [he]
  simpa only [zero_add,add_zero,width_word] using controlled_value ht hc 0

private theorem entryCost (i : Positions s q) :
    Computes (fun v : ChargeInput s q => (chargeEntry v i : Word (2*logSize s+12)))
      (9000*(logSize s+1)) := by
  have hl : Projection (fun v : ChargeInput s q => v.2.2.1 i) :=
    (get_proj i).comp (Projection.fst.comp (Projection.snd.comp Projection.snd))
  have hr : Projection (fun v : ChargeInput s q => v.2.2.2 i) :=
    (get_proj i).comp (Projection.snd.comp (Projection.snd.comp Projection.snd))
  exact (entryCore (d:=2*logSize s+12) Projection.fst hl hr i.val).mono
    (show _ ≤ 9000*(logSize s+1) by unfold addBudget; omega)

private theorem sumCost (hq : q = paperWidth s) :
    ExactWord (2*logSize s+12) (fun v : ChargeInput s q => digitPower v.1.val v.2.2)
      (100000*s) := by
  have hb (v : ChargeInput s q) : (∑ i, chargeEntry v i) < 2^(2*logSize s+12) :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (powerBound v)
  have ht := exactWordSum chargeEntry hb entryCost
  have hh := label_budget (R:=Positions s q) hq (by rw [Fintype.card_fin])
  have he := Nat.mul_le_mul_left (Fintype.card (Positions s q))
    (show 9000*(logSize s+1)+addBudget (2 * logSize s+12) ≤ 12000*(logSize s+1) by
      unfold addBudget; omega)
  rw [Nat.mul_left_comm _ 12000] at he
  exact ⟨ht.bound,ht.circuit.mono (show _ ≤ 100000*s by omega)⟩

private theorem scaleCost (hs : 1 ≤ s) (hl : 4 ≤ logSize s) :
    ExactWord (2*logSize s+12) (fun v : ChargeInput s q => 2*v.1.val*(logSize s+6))
      (1000000*s) := by
  let I := Fin (2*(logSize s+6))
  let f := fun v : ChargeInput s q => fun _ : I => v.1.val
  have he (v : ChargeInput s q) : (∑ i, f v i) = 2*v.1.val*(logSize s+6) := by
    simp [f,I]; ring
  have hb (v : ChargeInput s q) : (∑ i, f v i) < 2^(2*logSize s+12) := by
    rw [he,mul_right_comm]
    exact scaleBound v
  have hh := exactWordSum f hb (g:=0) (fun _ =>
    Computes.proj ((Projection.widen (logSize s) (2*logSize s+12)).comp Projection.fst))
  simp only [he,I,Fintype.card_fin,zero_add] at hh
  exact ⟨hh.bound,hh.circuit.mono (totalBound hs hl)⟩

theorem chargePower_cost (hq : q = paperWidth s) (hs : 1 ≤ s) (hl : 4 ≤ logSize s) :
    ExactWord (2*logSize s+12) (chargePower (s:=s) (q:=q)) (10000000*s) := by
  have ha : Projection (fun v : ChargeInput s q => v.2.1) :=
    Projection.fst.comp Projection.snd
  have hb := ExactWord.field ha (show 2*logSize s+6 ≤ 2*logSize s+12 by omega)
  have hc := (hb.plus (sumCost hq) powerBound).sub (scaleCost hs hl)
  have h : logSize s ≤ 4*s :=
    (Nat.lt_two_pow_self (n:=logSize s)).le.trans (by
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds hs).2.1).trans ?_
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega)))
  exact ⟨hc.bound,hc.circuit.mono (show _ ≤ 10000000*s by unfold addBudget; omega)⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
