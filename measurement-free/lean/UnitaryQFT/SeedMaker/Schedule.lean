import UnitaryQFT.Small.Trial
import UnitaryQFT.Inner.Stage
import UnitaryQFT.Bootstrap.Count

/-! Split the padded seed into logarithmically many equal subwords. The product of a subword width and its address length is at most the padded width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}


def indexBits (z : Setup) (t : ℕ) := Nat.clog 2 (z.group*(3*(t+2)))
def parts (z : Setup) (t : ℕ) := 2^indexBits z t
def step (z : Setup) (t : ℕ) := 2^(t-indexBits z t)
def orderBits (z : Setup) (t : ℕ) := indexBits z t+3

theorem bounds (z : Setup) (t : ℕ) :
    z.group*(3*(t+2)) ≤ parts z t ∧ parts z t ≤ 6*z.group*(t+2) := by
  have ha := Nat.le_mul_of_pos_left (3*(t+2)) z.positive
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
    (by omega : 1 < z.group*(3*(t+2)))
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hl : parts z t ≤ 2^((Nat.clog 2 (z.group*(3*(t+2)))).pred+1) :=
    Nat.pow_le_pow_right (by decide) (by unfold indexBits;rw [Nat.pred_eq_sub_one];omega)
  rw [pow_succ] at hl
  have he : 6*z.group*(t+2) = z.group*(3*(t+2))*2 := by ring
  omega

set_option maxHeartbeats 600000 in
theorem headroom (z : Setup) :
    ∀ᶠ t : ℕ in atTop, parts z t*(8*parts z t*(t+8)^4) ≤ 2^t := by
  have hh : Tendsto (fun t : ℕ => 2^t : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self (n:=n)).le) tendsto_id
  filter_upwards [hh.eventually (paper_growth (8*(6*z.group)^2*4^4))] with t ht
  rw [Nat.log_pow (by decide : 1 < 2)] at ht
  calc
    _ ≤ 6*z.group*(t+2)*(8*(6*z.group*(t+2))*(4*(t+2))^4) := by
      have := (bounds z t).2
      have : t+8 ≤ 4*(t+2) := by omega
      gcongr
    _ = 8*(6*z.group)^2*4^4*(t+2)^6 := by ring
    _ ≤ 8*(6*z.group)^2*4^4*(t+2)^16 := by gcongr <;> omega
    _ ≤ _ := ht.le

structure Width (z : Setup) (w h n t m : ℕ) : Prop where
  split : Split w h n t m
  fits : z.Fits n (2*h)
  many : t+2 ≤ n
  sparse : 2^m*(t+8)^4 ≤ h
  power : ∃ a : ℕ, h = 2^a

theorem scheduled (z : Setup) :
    ∀ᶠ t : ℕ in atTop, Width z (2^t) (step z t) (parts z t) t (orderBits z t) := by
  filter_upwards [headroom z,eventually_ge_atTop z.threshold] with t ht hz
  have hl := (bounds z t).1
  have hg := Nat.le_mul_of_pos_left (3*(t+2)) z.positive
  have hn : 0 < parts z t := by omega
  have he : 2^orderBits z t = 8*parts z t := by
    rw [orderBits,pow_add,parts];ring
  have hp : parts z t ≤ 2^t :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have hd : indexBits z t ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have hh : parts z t*step z t = 2^t := by
    rw [parts,step,←pow_add,Nat.add_sub_of_le hd]
  have hu : 8*parts z t*(t+8)^4 ≤ step z t :=
    Nat.le_of_mul_le_mul_left (ht.trans_eq hh.symm) hn
  have ha : 32*(t+2) ≤ step z t := by
    apply le_trans _ hu
    have := Nat.le_mul_of_pos_right (8*parts z t) (by positivity : 0 < (t+8)^4)
    have h₀ : 2*(8*parts z t) ≤ 8*parts z t*(t+8)^4 := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (by have := Nat.le_self_pow (by decide : 4 ≠ 0) (t+8);omega)
    omega
  have hc : Nat.clog 2 (2*step z t) ≤ t+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hs : parts z t ≤ step z t :=
    (show parts z t ≤ 8*parts z t*(t+8)^4 by
      have := Nat.le_mul_of_pos_right (8*parts z t) (by positivity : 0 < (t+8)^4)
      omega).trans hu
  have hb : 2 ∣ step z t := by
    by_cases h : indexBits z t = t
    · rw [step,h,Nat.sub_self,pow_zero] at ha;omega
    · exact dvd_pow_self 2 (by omega : t-indexBits z t ≠ 0)
  refine ⟨⟨hh,rfl,he,ha,hb⟩,⟨⟨by omega,?_⟩,by omega,by omega⟩,
    by omega,he ▸ hu,⟨_,rfl⟩⟩
  exact (Nat.mul_le_mul_left z.group (by omega)).trans hl

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
