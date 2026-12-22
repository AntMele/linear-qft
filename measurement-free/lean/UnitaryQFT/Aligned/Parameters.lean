import UnitaryQFT.Aligned.Plan
import UnitaryQFT.Multiplicity.Generate
import UnitaryQFT.Select.Parameters
import UnitaryQFT.Paper.WordSize

/-! The local windows and the single group with access to the full register can both use the same linear size lookup circuit. These powers leave room for its logarithmic overhead. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


open Select Filter Product.Cyclic.Fixed

def depthOf (p : ℕ) := smallWidth p - (Nat.log 2 p+1)
def levelOf (p : ℕ) := p - smallWidth p
def globalSlots (p : ℕ) := 64*2^p / 2^cutoff p

theorem depth_identity (p : ℕ) : depthOf p + (Nat.log 2 p+1) = smallWidth p := by
  unfold depthOf smallWidth cutoff;omega

theorem tape_width (p : ℕ) :
    2^depthOf p * p ≤ 2^smallWidth p := by
  calc
    _ ≤ 2^depthOf p * 2^(Nat.log 2 p+1) :=
      Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le
    _ = _ := by rw [←pow_add,depth_identity]

theorem windows (hp : 2 ≤ p) (h : smallWidth p ≤ p) :
    SizePlan p (levelOf p) (smallWidth p) (depthOf p) := by
  have he : levelOf p+smallWidth p=p := Nat.sub_add_cancel h
  have hb : (p+2)^6 ≤ 2^smallWidth p :=
    (Select.threshold (by omega)).trans (Nat.pow_le_pow_right (by decide) (by unfold smallWidth;omega))
  have hs : p+2 ≤ (p+2)^6 := Nat.le_self_pow (by decide) _
  refine ⟨hp,he,by omega,by unfold depthOf smallWidth cutoff;omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
  apply (slots_space p).trans
  have hl := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
  calc
    2*2^p = 4*2^levelOf p * 2^depthOf p * 2^(Nat.log 2 p) := by
      conv_lhs => rw [←he,←depth_identity,pow_add,pow_add,pow_succ]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem global_budget (hp : 1 ≤ p) :
    globalSlots p * (p+2)^6 ≤ 64*2^p :=
  (Nat.mul_le_mul_left _ (Select.threshold hp)).trans (Nat.div_mul_le_self _ _)

theorem local_budget (c : Machine) :
    ∀ᶠ p in atTop, allowance c * (2^depthOf p+1) * ((smallWidth p+1)+2)^5 ≤ 2^(smallWidth p+1) := by
  filter_upwards [paper_growth (allowance c*20^5)] with p hp
  have hd : (smallWidth p+1)+2 ≤ 20*(Nat.log 2 p+2) := by unfold smallWidth cutoff;omega
  have hh : allowance c * ((smallWidth p+1)+2)^5 ≤ p := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)) ?_
    rw [mul_pow,←mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 16))).trans hp.le
  calc
    _ = (2^depthOf p+1)*(allowance c * ((smallWidth p+1)+2)^5) := by ring
    _ ≤ (2^depthOf p*2)*p := Nat.mul_le_mul (by have := Nat.two_pow_pos (depthOf p);omega) hh
    _ ≤ _ := by rw [pow_succ];have := tape_width p;ring_nf at this ⊢;omega

set_option maxHeartbeats 600000 in
theorem global_budget_ok (c : Machine) :
    ∀ᶠ p in atTop, allowance c * (globalSlots p+1) * (p+2)^5 ≤ 2^p := by
  filter_upwards [Select.growth 1,eventually_ge_atTop (1:ℕ),eventually_ge_atTop (65*allowance c)] with p hg hp ha
  rw [one_mul] at hg
  have he : (globalSlots p+1) * (p+2)^6 ≤ 65*2^p := by
    have := global_budget hp
    have := (Nat.pow_le_pow_right (by omega : 0 < p+2) (by decide : 6 ≤ 16)).trans hg.le
    rw [add_mul,one_mul];omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p+2)
  rw [mul_assoc,←pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ he).trans (by ring_nf; have := Nat.mul_le_mul_right (2^p) ha;ring_nf at this;omega)

end Aligned

end UnitaryQFT.Preprocessing.Wired
