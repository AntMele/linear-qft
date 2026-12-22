import UnitaryQFT.Small.Coin
import UnitaryQFT.Small.Screens

/-! On one subword all address screens and the leading-zero test fit in a linear-size circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


def validSlice (v : Slice w h t m) :=
  (∀ i, screen (bundle v) i) ∧ allowed (h:=h) v.1.1 v.1.2.2.2.2 v.2.2.2

instance (v : Slice w h t m) : Decidable (validSlice v) :=
  by unfold validSlice; infer_instance

def runSlice (v : Slice w h t m) := decide (validSlice v)

def unitCost (C : ℕ) := 130*C+250000

theorem runSlice_cost {C : ℕ} (u : Room h m C) (q : Split w h n t m)
    (hy : K₀*(t+8)^3 ≤ h) :
    Computes (runSlice (w:=w) (h:=h) (t:=t) (m:=m)) (unitCost C*h) := by
  obtain ⟨_,hm,hd⟩ := q.used
  have hc := (bundle_cost (w:=w) (t:=t) u).seq
    (Computes.every (f:=fun v i => decide (screen v i)) (screen_cost hm hd))
  rw [Fintype.card_fin] at hc
  have hi : h ≤ w := q.total ▸ Nat.le_mul_of_pos_left h q.positive.2.2
  have hr : Projection (fun v : Slice w h t m =>
      ((v.1.1,v.1.2.2.2.2),v.2.2.2)) :=
    projPair (projPair (Projection.fst.comp Projection.fst)
      (Projection.snd.comp (Projection.snd.comp (Projection.snd.comp
        (Projection.snd.comp Projection.fst)))))
      (Projection.snd.comp (Projection.snd.comp Projection.snd))
  have hb := hc.conjunction ((allowed_cost q.bits hd hm q.positive.1 hi).pre hr)
  have he : 130*(C*h)+K₀*(50000*(t+8)^3+51)+
      (2*(K₀*(12000*(t+8))+3000*(t+8))+10000*(t+8)+100000*h)+51 ≤ unitCost C*h := by
    have hh : t+8 ≤ K₀*(t+8) := Nat.le_mul_of_pos_left _ (by positivity)
    have hz : K₀*(t+8) ≤ K₀*(t+8)^3 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    have ht : K₀ ≤ K₀*(t+8) := Nat.le_mul_of_pos_right _ (by omega)
    have hp := q.positive.1
    unfold unitCost
    ring_nf at hy hh hz ht ⊢
    omega
  convert hb.mono he using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [runSlice,validSlice,decide_eq_true_eq,Bool.and_eq_true]

end Small

end UnitaryQFT.Preprocessing.Wired
