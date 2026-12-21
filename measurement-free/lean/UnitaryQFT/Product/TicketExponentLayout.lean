import UnitaryQFT.Product.TicketWeight
import UnitaryQFT.Product.LabelQuery

/-! Recovering the dyadic exponent of a proposed Taylor term. Only the
degree and the active prefix matter. The stored Boolean is independent
of both the validity check and the exponent computation. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {s p q : ℕ}

def ticketSlot (p : ℕ) (z : Packed s q) (i : Positions s q) :=
  if i.val+1 ≤ z.2.1.val then
    let h := header p q (z.2.2 i)
    h.1 && h.2.1.1
  else true

def ticketValid (p : ℕ) (z : Packed s q) :=
  (decide (1 ≤ z.2.1.val) && decide (z.2.1.val < degree s q+1)) &&
    decide (∀ i, ticketSlot p z i = true)

def ticketPower (p : ℕ) (z : Packed s q) (i : Positions s q) :=
  if i.val+1 ≤ z.2.1.val then (header p q (z.2.2 i)).2.2.1.val else 0

def ticketDebit (z : Packed s q) (i : Positions s q) :=
  if i.val+1 ≤ z.2.1.val then 3+5*logSize s else 0

def ticketExponent (p : ℕ) (z : Packed s q) :=
  (∑ i, ticketPower p z i) - (∑ i, ticketDebit z i) - logSize s

def ticketInfo (p : ℕ) (z : Packed s q) : Bool × Word (2 * logSize s + 6) :=
  (ticketValid p z,↑(ticketExponent p z))

theorem ticketInfo_sound (p : ℕ) (z : Packed s q) (hz : z.1 = true)
    (hv : (ticketInfo p z).1 = true) :
    ∃ j : Terms s p q, Encodes (some j) z ∧ 0 < j.1.val ∧ ∀ i, coeff (j.2 i) ≠ 0 := by
  simp only [ticketInfo,ticketValid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hn : z.2.1.val ≤ degree s q := Nat.le_of_lt_succ hv.1.2
  have hex (i : Fin z.2.1.val) :
      ∃ l : Label s p q, z.2.2 (Fin.castLE hn i) = pack l ∧ coeff l ≠ 0 := by
    have hh := hv.2 (Fin.castLE hn i)
    rw [ticketSlot,if_pos (show (Fin.castLE hn i).val+1 ≤ z.2.1.val from i.isLt)] at hh
    cases hu : unpack p q (z.2.2 (Fin.castLE hn i)) with
    | none => simp [header,hu,Header,zeros_prod] at hh
    | some l =>
      refine ⟨l,(pack_unpack hu).symm,?_⟩
      simp only [header,hu,Option.elim_some,describe,Bool.true_and,decide_eq_true_eq] at hh
      simp [coeff,hh]
  choose f hf using hex
  refine ⟨⟨⟨z.2.1.val,hv.1.2⟩,f⟩,⟨hz,rfl,fun i => (hf i).1⟩,hv.1.1,fun i => (hf i).2⟩

theorem ticket_sums (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    {j : Terms s p q} {z : Packed s q} (hz : Encodes (some j) z) :
    ticketExponent p z = excess j := by
  have hq' : 0 < q := by rw [hq,paperWidth]; positivity
  have hn : j.1.val ≤ degree s q := by omega
  have he : (∑ i, exponent (j.2 i)) = ∑ i, ticketPower p z i := by
    apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
    · intro i hi
      rw [ticketPower,hz.2.1,if_neg (fun h : i.val+1 ≤ j.1.val => hi ⟨⟨_,h⟩,rfl⟩)]
    · intro i
      rw [ticketPower,hz.2.1,if_pos (show (Fin.castLE hn i).val+1 ≤ j.1.val from i.isLt),
        hz.2.2 i,header_pack hp hq' hs,power_describe (by omega) hs]
  have hc : (∑ _ : Fin j.1.val, (3+5*logSize s)) = ∑ i, ticketDebit z i := by
    apply Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
    · intro i hi
      rw [ticketDebit,hz.2.1,if_neg (fun h : i.val+1 ≤ j.1.val => hi ⟨⟨_,h⟩,rfl⟩)]
    · intro i
      rw [ticketDebit,hz.2.1,if_pos (show (Fin.castLE hn i).val+1 ≤ j.1.val from i.isLt)]
  rw [ticketExponent,← he,← hc,excess,Nat.sub_sub]
  simp

theorem ticketLimit {f : Positions s q → ℕ} (h : ∀ i, f i ≤ 8*2^logSize s) :
    (∑ i, f i) < 2^(2*logSize s+6) := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hd : degree s q ≤ 2*2^logSize s :=
    (Nat.div_le_self (4*s) q).trans (by omega)
  calc
    _ ≤ ∑ _ : Positions s q, 8*2^logSize s := sum_le_sum fun i _ => h i
    _ = degree s q * (8*2^logSize s) := by simp [Positions]
    _ ≤ (2*2^logSize s)*(8*2^logSize s) := Nat.mul_le_mul_right _ hd
    _ < 2^(2*logSize s+6) := by
      rw [pow_add,mul_comm 2 (logSize s),pow_mul]
      nlinarith [show 0 < (2:ℕ)^logSize s by positivity]

theorem ticketPower_limit (p : ℕ) (z : Packed s q) :
    (∑ i, ticketPower p z i) < 2^(2*logSize s+6) := by
  apply ticketLimit
  intro i
  rw [ticketPower]
  split
  · have := ZMod.val_lt (header p q (z.2.2 i)).2.2.1
    exact this.le.trans (by rw [pow_add]; omega)
  · omega

theorem ticketDebit_limit (z : Packed s q) :
    (∑ i, ticketDebit z i) < 2^(2*logSize s+6) := by
  apply ticketLimit
  intro i
  have := Nat.lt_two_pow_self (n:=logSize s)
  rw [ticketDebit]
  split <;> omega

theorem ticketInfo_eq (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    {j : Terms s p q} {z : Packed s q} (hz : Encodes (some j) z) (hj : 0 < j.1.val) :
    (ticketInfo p z).2.val = excess j ∧
    ((ticketInfo p z).1 = true ↔ ∀ i, coeff (j.2 i) ≠ 0) := by
  have hq' : 0 < q := by rw [hq,paperWidth]; positivity
  have hn : j.1.val ≤ degree s q := by omega
  have he (i : Fin j.1.val) :
      ticketSlot p z (Fin.castLE hn i) = true ↔ coeff (j.2 i) ≠ 0 := by
    rw [ticketSlot,hz.2.1,if_pos (show (Fin.castLE hn i).val+1 ≤ j.1.val from i.isLt),
      hz.2.2 i,header_pack hp hq' hs]
    simp [describe,coeff]
  constructor
  · change (↑(ticketExponent p z) : Word (2 * logSize s + 6)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt _, ticket_sums hp hq hs hz]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (ticketPower_limit p z)
  · simp only [ticketInfo,ticketValid,Bool.and_eq_true,decide_eq_true_eq,hz.2.1]
    constructor
    · exact fun h i => (he i).mp (h.2 _)
    · intro h
      refine ⟨⟨hj,j.1.isLt⟩,fun i => ?_⟩
      by_cases hi : i.val+1 ≤ j.1.val
      · exact (he ⟨i.val,hi⟩).mpr (h _)
      · rw [ticketSlot,hz.2.1,if_neg hi]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
