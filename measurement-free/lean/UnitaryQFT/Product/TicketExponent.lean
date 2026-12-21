import UnitaryQFT.Product.TicketExponentLayout

/-! Computing the validity bit and the exponent takes a constant
number of word operations per label. In particular we need no variable
integer multiplication to subtract the cost of the active addresses. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {s p q : ℕ}

private theorem degreeField (s q : ℕ) :
    ExactWord (logSize s) (fun z : Packed s q => z.2.1.val) 0 :=
  ExactWord.field (Projection.fst.comp Projection.snd) le_rfl

private theorem slotHeader (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (i : Positions s q) :
    Computes (fun z : Packed s q => header p q (z.2.2 i)) (36000*(logSize s+1)) :=
  (header_cost hp hq hs).pre ((get_proj i).comp (Projection.snd.comp Projection.snd))

private theorem slotCost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (i : Positions s q) :
    Computes (fun z : Packed s q => ticketSlot p z i) (38000*(logSize s+1)) := by
  have ha := (degreeField s q).test (i.val+1)
  have hc : Computes (fun h : Header s => h.1 && h.2.1.1) 51 :=
    (Computes.proj Projection.fst).conjunction
      (Computes.proj (Projection.fst.comp (Projection.fst.comp Projection.snd)))
  have hb := (slotHeader hp hq hs i).seq hc
  convert (controlled_value ha hb true).mono
    (show _ ≤ 38000*(logSize s+1) by rw [width_bool]; omega) using 1
  funext z
  simp [ticketSlot]

theorem ticketValid_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s) :
    Computes (ticketValid (s:=s) (q:=q) p) (314000*s) := by
  have ha := ((degreeField s q).test 1).conjunction ((degreeField s q).below (degree s q+1))
  have hb := Computes.every (f:=ticketSlot p) (slotCost hp hq hs)
  have hc : logSize s + 1 ≤ s := by
    have := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _)
    change logSize s ≤ paperWidth s at this
    have : 0 < q := by rw [hq,paperWidth]; positivity
    omega
  have hh := label_budget (R:=Positions s q) hq (by rw [Fintype.card_fin])
  have hd := Nat.mul_le_mul_left (Fintype.card (Positions s q))
    (show 38000*(logSize s+1)+51 ≤ 39000*(logSize s+1) by omega)
  rw [Nat.mul_left_comm _ 39000] at hd
  convert (ha.conjunction hb).mono (show _ ≤ 314000*s by omega) using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [ticketValid]

private theorem powerCost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (i : Positions s q) :
    Computes (fun z : Packed s q => (ticketPower p z i : Word (2 * logSize s + 6)))
      (40000*(logSize s+1)) := by
  have ha := (degreeField s q).test (i.val+1)
  have hc : Projection (fun h : Header s => h.2.2.1) :=
    Projection.fst.comp (Projection.snd.comp Projection.snd)
  have hb := (slotHeader hp hq hs i).map
    ((Projection.widen (logSize s + 2) (2 * logSize s + 6)).comp hc)
  convert (controlled_value ha hb 0).mono
    (show _ ≤ 40000*(logSize s+1) by rw [width_word]; omega) using 1
  funext z
  simp [ticketPower,apply_ite Nat.cast]

private theorem debitCost (i : Positions s q) :
    Computes (fun z : Packed s q => (ticketDebit z i : Word (2 * logSize s + 6)))
      (2000*(logSize s+1)) := by
  have ha := (degreeField s q).test (i.val+1)
  have hb := Computes.proj (Projection.const (A:=Packed s q)
    (↑(3+5*logSize s : ℕ) : Word (2 * logSize s + 6)))
  convert (controlled_value ha hb 0).mono
    (show _ ≤ 2000*(logSize s+1) by rw [width_word]; omega) using 1
  funext z
  simp [ticketDebit,apply_ite Nat.cast]

theorem exactWordSum {X I : Type} [Reg X] [Fintype I] [DecidableEq I]
    {n g : ℕ} (f : X → I → ℕ) (hb : ∀ x, (∑ i, f x i) < 2^n)
    (hc : ∀ i, Computes (fun x => (f x i : Word n)) g) :
    ExactWord n (fun x => ∑ i, f x i) (Fintype.card I*(g+addBudget n)) := by
  refine ⟨hb,?_⟩
  have aux (S : Finset I) : Computes (fun x => ∑ i ∈ S, (f x i : Word n))
      (S.card*(g+addBudget n)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Computes.proj (Projection.const (A:=X) (0:Word n))
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,Nat.succ_mul]
      simp_rw [sum_insert hi]
      rw [show S.card*(g+addBudget n)+(g+addBudget n) =
        g + S.card*(g+addBudget n) + addBudget n by omega]
      exact (hc i).plusWords ih
  simpa only [Nat.cast_sum,card_univ] using aux univ

theorem ticketExponent_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s) :
    ExactWord (2 * logSize s + 6) (ticketExponent (s:=s) (q:=q) p) (800000*s) := by
  have ha := exactWordSum (ticketPower (s:=s) (q:=q) p) (ticketPower_limit p)
    (powerCost hp hq hs)
  have hb := exactWordSum (ticketDebit (s:=s) (q:=q)) ticketDebit_limit debitCost
  have hc : logSize s < 2^(2*logSize s+6) :=
    (Nat.lt_two_pow_self (n:=logSize s)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hd := (ha.sub hb).sub (ExactWord.const hc)
  have hh := label_budget (R:=Positions s q) hq (by rw [Fintype.card_fin])
  have he := Nat.mul_le_mul_left (Fintype.card (Positions s q))
    (show 40000*(logSize s+1)+addBudget (2 * logSize s+6) ≤ 42000*(logSize s+1) by
      unfold addBudget; omega)
  have hf := Nat.mul_le_mul_left (Fintype.card (Positions s q))
    (show 2000*(logSize s+1)+addBudget (2 * logSize s+6) ≤ 4000*(logSize s+1) by
      unfold addBudget; omega)
  rw [Nat.mul_left_comm _ 42000] at he
  rw [Nat.mul_left_comm _ 4000] at hf
  have hl : logSize s + 1 ≤ s := by
    have := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _)
    change logSize s ≤ paperWidth s at this
    have : 0 < q := by rw [hq,paperWidth]; positivity
    omega
  exact ⟨hd.bound,hd.circuit.mono (show _ ≤ 800000*s by omega)⟩

theorem ticketInfo_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (_hl : 4 ≤ logSize s) :
    Computes (ticketInfo (s:=s) (q:=q) p) (2000000*s) :=
  ((ticketValid_cost hp hq hs).pair (ticketExponent_cost hp hq hs).circuit).mono
    (show _ ≤ 2000000*s by omega)

open scoped Classical in
theorem ticketInfo_gates (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) :
    Gates 3 (move (write (ticketInfo (s:=s) (q:=q) p))) (2000010*s) (2000010*s) := by
  have hc := copy_compute (ticketInfo_cost hp hq hs hl)
  rw [width_prod,width_bool,width_word] at hc
  have h := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)
  change logSize s ≤ paperWidth s at h
  exact hc.mono (show _ ≤ 2000010*s by omega) (show _ ≤ 2000010*s by omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
