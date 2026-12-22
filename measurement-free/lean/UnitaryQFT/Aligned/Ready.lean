import UnitaryQFT.Aligned.Parameters

/-! For large p the same partition admits the count circuit, the local data lookups and all queries to the full input. -/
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


open Select Filter

def groupsOf (p : ℕ) := 2^levelOf p + 2^levelOf p

theorem long_enough (hp : 2 ≤ p) : (p+2)^6*(p+2)^6 ≤ 2^smallWidth p := by
  have hr := Select.threshold (by omega : 1 ≤ p)
  apply (Nat.mul_le_mul hr hr).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold smallWidth;omega)

theorem multiple (c : Machine) (hp : 2 ≤ p) (h : smallWidth p ≤ p) (hc : 3*allowance c ≤ p) :
    Multiplicity.Ready c (groupsOf p) (slots p) p (levelOf p+1) := by
  refine ⟨by rw [groupsOf,pow_succ];omega, Sampling.budget hp,?_⟩
  have hh : 3*allowance c ≤ (p+2)^6 :=
    hc.trans ((Nat.le_add_right p _).trans (Nat.le_self_pow (by decide) _))
  have hg : groupsOf p+1 ≤ 2^levelOf p*3 := by
    have := Nat.two_pow_pos (levelOf p)
    unfold groupsOf;omega
  calc
    _ ≤ allowance c * (2^levelOf p*3) * (p+2)^6 := by gcongr
    _ = 2^levelOf p*(3*allowance c*(p+2)^6) := by ring
    _ ≤ 2^levelOf p * 2^smallWidth p :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hh).trans (long_enough hp))
    _ = _ := by rw [←pow_add,(windows hp h).split]

structure Ready (c : Machine) (p : ℕ) : Prop where
  large : 1024 ≤ p
  localSize : smallWidth p + 1 ≤ p
  blocks : SizePlan p (levelOf p) (smallWidth p) (depthOf p)
  counts : Multiplicity.Ready c (groupsOf p) (slots p) p (levelOf p+1)
  nearby : allowance c * (2^depthOf p+1) * (smallWidth p+1+2)^5 ≤ 2^(smallWidth p+1)
  distant : allowance c * (globalSlots p+1) * (p+2)^5 ≤ 2^p

theorem ready (c : Machine) : ∀ᶠ p in atTop, Ready c p := by
  filter_upwards [eventually_ge_atTop (1024:ℕ), eventually_ge_atTop (3*allowance c),
    widths,local_budget c,global_budget_ok c] with p hp hc hw hs hg
  have hl := (Nat.le_self_pow (by decide : 3 ≠ 0) (smallWidth p+2)).trans hw.1
  exact ⟨hp,by omega,windows (by omega) (by omega),multiple c (by omega) (by omega) hc,hs,hg⟩

theorem word_divides (h : Ready c p) : Dyadic.wordWidth p ∣ 2^smallWidth p := by
  have hh : Dyadic.wordWidth p ≤ 2^smallWidth p := by
    have hi := h.large
    have he := (Dyadic.word_range p).2
    have hs : p+2 ≤ (p+2)^6 := Nat.le_self_pow (by decide) _
    apply le_trans _ (long_enough h.blocks.positive)
    exact (show Dyadic.wordWidth p ≤ (p+2)*(p+2) by nlinarith).trans (Nat.mul_le_mul hs hs)
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)

theorem ledger_width (h : Ready c p) :
    rows c (levelOf p) * 2^depthOf p * p ≤ c.ratio*8*2^p := by
  rw [mul_assoc]
  apply (Nat.mul_le_mul (rows_le c (levelOf p)) (tape_width p)).trans
  rw [mul_assoc,←pow_add,h.blocks.split]

theorem windows_width (h : Ready c p) :
    rows c (levelOf p) * 2^smallWidth p ≤ c.ratio*8*2^p := by
  apply (Nat.mul_le_mul_right _ (rows_le c (levelOf p))).trans
  rw [mul_assoc,←pow_add,h.blocks.split]

end Aligned

end UnitaryQFT.Preprocessing.Wired
