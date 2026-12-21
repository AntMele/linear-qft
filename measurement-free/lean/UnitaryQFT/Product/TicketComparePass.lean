import UnitaryQFT.Product.TicketCompareRead

/-! First read the selected digits in parallel. Then test the two
digits in each active slot. The degree controls just the final test,
so inactive slots can have arbitrary addresses. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort
open scoped Real Classical
variable {s q K D L b : ℕ}

namespace Ticket

abbrev Tests (s K : ℕ) := Word (logSize s) × (Fin K → Bool) × (Fin K → Bool)

def required (z : Tests s K) (i : Fin K) :=
  if i.val+1 ≤ z.1.val then z.2.1 i && z.2.2 i else true

theorem required_cost (i : Fin K) :
    Computes (fun z : Tests s K => required z i) (600*(logSize s+1)) := by
  have hc : ExactWord (logSize s) (fun z : Tests s K => z.1.val) 0 :=
    ExactWord.field Projection.fst le_rfl
  have ha : Projection (fun z : Tests s K => z.2.1 i) :=
    (get_proj i).comp (Projection.fst.comp Projection.snd)
  have hb : Projection (fun z : Tests s K => z.2.2 i) :=
    (get_proj i).comp (Projection.snd.comp Projection.snd)
  have hh := controlled_value (hc.test (i.val+1))
    ((Computes.proj ha).conjunction (Computes.proj hb)) true
  convert hh.mono (by rw [width_bool]; omega : _ ≤ 600*(logSize s+1)) using 1
  funext z
  simp [required]

theorem tests_cost (hq : q = paperWidth s) :
    Computes (fun z : Tests s (degree s q) => decide (∀ i, required z i = true))
      (6000*s) := by
  have hc := Computes.every (f:=required (s:=s) (K:=degree s q)) required_cost
  have hh := label_budget (R:=Fin (degree s q)) hq (by rw [Fintype.card_fin])
  have hu := Nat.mul_le_mul_left (Fintype.card (Fin (degree s q)))
    (show 600*(logSize s+1)+51 ≤ 750*(logSize s+1) by omega)
  rw [Nat.mul_left_comm _ 750] at hu
  convert hc.mono (by omega : _ ≤ 6000*s) using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp

theorem power_le (hs : 2 ≤ s) : 2^(logSize s+6) ≤ 4*(64*s) := by
  have he : 2^logSize s ≤ 4*s := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2)
      (paper_width_bounds (show 1 ≤ s by omega)).2.1).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))
  rw [pow_add]
  omega

end Ticket

/-- An arbitrary addressed-read circuit of sufficient length can be used
here, with no change to the sampler or to its distribution. -/
theorem digitPass_read (hq : q = paperWidth s) (hs : 2 ≤ s)
    (hL : 64*s ≤ L) (hn : degree s q ≤ degree L D)
    (hu : Computes (readAt (s:=L) (q:=D)) b) :
    Computes (fun z : Word (logSize s) × Digits s (degree s q) =>
      decide (digitPass z.1.val z.2)) (4*b+420000*s) := by
  have h₁ := Ticket.batch_cost
    ((Ticket.power_le hs).trans (Nat.mul_le_mul_left _ hL)) hn hu (digitBit (π/4))
  have h₂ := reciprocalBits_cost hq hs
  let X := Word (logSize s) × Digits s (degree s q)
  have hp : Projection (fun z : X => z.1) := Projection.fst
  have hh := (Computes.proj hp).pair
    ((h₁.pre (Projection.fst.comp Projection.snd)).pair
      (h₂.pre (Projection.snd.comp Projection.snd)))
  have hn' : degree s q ≤ 4*s := Nat.div_le_self _ _
  convert (hh.seq (Ticket.tests_cost hq)).mono (by omega : _ ≤ 4*b+420000*s) using 1
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  unfold digitPass
  apply forall_congr'
  intro i
  by_cases hi : i.val < z.1.val
  · simp [Ticket.required,hi,show i.val+1 ≤ z.1.val from hi]
  · simp [Ticket.required,hi,show ¬i.val+1 ≤ z.1.val from hi]

theorem digitPass_size (hq : q = paperWidth s) (hs : 17 ≤ s) :
    degree s q ≤ degree (64*s) (paperWidth (64*s)) := by
  have hl : 6 ≤ logSize s := by
    have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    apply Nat.lt_of_not_ge
    intro hn
    have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have hb : logSize (64*s) ≤ logSize s+6 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    rw [pow_add]
    omega
  have hc : paperWidth (64*s) ≤ 64*q := by
    have hv := (paper_width_bounds (show 1 ≤ s by omega)).2.2.1
    rw [← hq] at hv
    refine (paper_width_bounds (by omega : 1 ≤ 64*s)).2.2.2.1.trans ?_
    have hw := Nat.pow_le_pow_left (show logSize (64*s) ≤ 2*logSize s by omega) 4
    rw [mul_pow] at hw
    omega
  have hm : 0 < paperWidth (64*s) := by unfold paperWidth; positivity
  apply (Nat.le_div_iff_mul_le hm).mpr
  calc
    _ ≤ degree s q * (64*q) := Nat.mul_le_mul_left _ hc
    _ = 64*(degree s q*q) := by ring
    _ ≤ 64*(4*s) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self (4*s) q)
    _ = _ := by ring

theorem digitPass_cost (hq : q = paperWidth s) (hs : 17 ≤ s)
    (hu : Computes (readAt (s:=64*s) (q:=paperWidth (64*s))) b) :
    Computes (fun z : Word (logSize s) × Digits s (degree s q) =>
      decide (digitPass z.1.val z.2)) (4*b+420000*s) :=
  digitPass_read hq (by omega) le_rfl (digitPass_size hq hs) hu

/-- A direct choice of the bit-read circuit, using the proved sorting
network. Its log-squared overhead comes only from the addressed reads. -/
theorem digitPass_lookup (hq : q = paperWidth s) (hs : 17 ≤ s) :
    Computes (fun z : Word (logSize s) × Digits s (degree s q) =>
      decide (digitPass z.1.val z.2)) (50000000*s*(logSize s+7)^2) := by
  have hb : logSize (64*s) ≤ logSize s+6 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    rw [pow_add]
    omega
  apply (digitPass_cost hq hs (readAt_lookup rfl (by omega))).mono
  have hh : s ≤ s*(logSize s+7)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hl := Nat.mul_le_mul_left (4*(162464*(64*s)))
    (Nat.pow_le_pow_left (show logSize (64*s)+1 ≤ logSize s+7 by omega) 2)
  rw [mul_assoc] at hl
  linarith

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
