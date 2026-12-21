import UnitaryQFT.Inner.Sizes

/-! The smaller product list is reused in every cell. Each normalized diagonal is close to the ideal phase with a single common factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}

open Calibration Payloads


/-- Incorrect trials must fit the gate budget as well. -/
def Sized (X : Bootstrap.ProductList) (s C : ℕ) :=
  X.width ≤ C*s ∧ X.gates.length ≤ C*s

namespace Setup

variable {z : Setup} {C j : ℕ} {X : Bootstrap.ProductList}

def charge (z : Setup) (C j : ℕ) := Payloads.factor z.reader 2 (localFactor C j)

def cells (z : Setup) (i : Index I) (h : z.Room i.count s) (j : ℕ)
    (X : Bootstrap.ProductList) :=
  z.generate i h (localList s j X.gates)

theorem cells_size (h : z.Fits i.count s) (hx : Inner.Sized X s C) (j : ℕ) :
    Size (z.cells i h.toRoom j X) (z.charge C j*i.count*(s+1)) := by
  let M := Classical.choice (z.matrices i h.nonempty)
  have hc := local_size j X.gates h.word hx.1 hx.2
  have he : z.group ≤ i.count :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*(Nat.clog 2 s+1))).trans h.large
  have ht : Nat.clog 2 s ≤ i.count := le_trans
    (by omega : Nat.clog 2 s ≤ 3*(Nat.clog 2 s+1))
    ((Nat.le_mul_of_pos_left _ z.positive).trans h.large)
  exact (pipeline_size M h.ready (hc.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)))).mono
    (Payloads.linear z.reader h.nonempty z.positive he ht h.counter)

set_option maxHeartbeats 1300000 in
theorem cells_has (h : z.Fits i.count s) (hx : X.Fits s C) (hj : Good C j)
    (hd : ∃ t, s = 2^t) :
    ∃ (δ : ℂ) (U : Input I s → ℂ), ‖δ‖ ≤ 1 ∧ ‖1-δ‖ ≤ 1/64 ∧
      Has (z.cells i h.toRoom j X) (diagonal U) ∧
      ∀ x, ‖U x - ((3/4:ℂ)*δ) * ideal x‖ ≤ 1/2^(s*(limit z.group i.count+1)) := by
  have hh : 16 ≤ s := by have := h.minimal; unfold threshold at this; omega
  obtain ⟨L,hL,a,v,hv⟩ := hj hd hh X hx
  let M := Classical.choice (z.matrices i h.nonempty)
  let t := Arguments.exponent z.reader i.count
  have hw := (width_ge C hh).1
  refine ⟨L.mean^t,fun x => target M h.ready (response L) x x,?_,?_,?_,?_⟩
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv.mean_norm
  · have he := Inverse.unit_power_difference (show ‖(1:ℂ)‖ ≤ 1 by simp) hv.mean_norm t
    rw [one_pow] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hv.loss_le (Nat.cast_nonneg _)).trans (h.near hw))
  · have hh' := pipeline_has (f:=response L) (u:=localList s j X.gates) M h.ready hL
      (fun y => (hv.axis y).2)
    simpa only [target,batch,diagonal_apply_eq] using hh'
  · intro x
    have hu := target_bound M h.ready hv (by omega) (h.dense hw) hw
    have he := (entry_le_op _ x x).trans hu
    rw [Matrix.sub_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul] at he
    exact he.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hw)))

end Setup

end Inner

end UnitaryQFT.Preprocessing.Wired
