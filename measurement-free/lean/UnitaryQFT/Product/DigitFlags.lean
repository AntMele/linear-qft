import UnitaryQFT.Product.DigitTrialData
import UnitaryQFT.Product.DigitCharge
import UnitaryQFT.Product.TicketComparePass

/-! A ticket is accepted if its active terms are valid and both
the digit tests and the remaining dyadic draw succeed. The inactive
branch bypasses the tests and sends degree zero. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding
open scoped Classical
variable {s p q b : ℕ}

def good (p : ℕ) (z : Packed s q × Coins s q) : Bool :=
  if z.1.1 then
    (ticketInfo p z.1).1 && decide (digitPass z.1.2.1.val z.2.1) &&
      decide (lowDraw (chargePower (s:=s) (q:=q)
        (z.1.2.1,(ticketInfo p z.1).2,z.2.1)) z.2.2)
  else true

def send (p : ℕ) (z : Packed s q × Coins s q) : Packed s q :=
  (good p z, if z.1.1 then z.1.2.1 else 0,z.1.2.2)

private theorem charge_check (hq : q = paperWidth s) (hs : 1 ≤ s) (hl : 4 ≤ logSize s) :
    Computes (fun z : ChargeInput s q × Word (32*s) =>
      decide (lowDraw (chargePower z.1) z.2)) (10100000*s) := by
  have h := chargePower_cost hq hs hl
  have hc := ((h.circuit.pre Projection.fst).pair
    (Computes.proj Projection.snd)).seq (lowTest_cost hs)
  have he (z : ChargeInput s q × Word (32*s)) :
      decide (lowDraw (chargePower z.1) z.2) =
        lowTest ((chargePower z.1 : Word (2*logSize s+12)),z.2) := by
    apply Bool.eq_iff_iff.mpr
    simp [lowTest,lowDraw,h.val]
  rw [funext he]
  exact hc.mono (by omega)

theorem send_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s) (hs' : 17 ≤ s)
    (hu : Computes (readAt (s:=64*s) (q:=paperWidth (64*s))) b) :
    Computes (send (s:=s) (q:=q) p) (4*b+15000000*s) := by
  have hl : 4 ≤ logSize s := by
    have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    omega
  let X := Packed s q × Coins s q
  have ha : Projection (fun z : X => z.1.1) := Projection.fst.comp Projection.fst
  have hd : Projection (fun z : X => z.1.2.1) :=
    Projection.fst.comp (Projection.snd.comp Projection.fst)
  have he : Projection (fun z : X => z.1.2.2) :=
    Projection.snd.comp (Projection.snd.comp Projection.fst)
  have hi : Projection (fun z : X => z.2.1) := Projection.fst.comp Projection.snd
  have hj : Projection (fun z : X => z.2.2) := Projection.snd.comp Projection.snd
  have ht := (ticketInfo_cost hp hq hs hl).pre
    (show Projection (fun z : X => z.1) from Projection.fst)
  have hc := ((Computes.proj hd).pair ((ht.map Projection.snd).pair (Computes.proj hi))).pair
    (Computes.proj hj)
  have hm := hc.seq (charge_check hq (by omega) hl)
  have hk := (digitPass_cost hq hs' hu).pre (projPair hd hi)
  have hb := ((ht.map Projection.fst).conjunction hk).conjunction hm
  have hg := controlled_value (Computes.proj ha) hb true
  have hw := controlled_value (Computes.proj ha) (Computes.proj hd) 0
  have hu' := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)
  change logSize s ≤ paperWidth s at hu'
  exact (hg.pair (hw.pair (Computes.proj he))).mono (by rw [width_word,width_bool]; omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
