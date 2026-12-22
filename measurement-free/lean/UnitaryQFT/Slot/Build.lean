import UnitaryQFT.Slot.Circuit
import UnitaryQFT.Digits.Verified

/-! Generate a coherent inverse from the signed rows and the common argument, with no supplied sample oracle. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

open Calibration Calibration.Recenter Inner Filter
variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {c : Machine}

structure Fits (c : Machine) (p s : ℕ) : Prop where
  large : 4 ≤ p
  short : s ≤ p
  ready : Select.Ready c (Select.slots p) (3+(s+(p-s)))
    (3+(Select.cutoff p+Select.cutoff p)) (Select.quota p)

theorem sufficient (c : Machine) : ∀ᶠ p in atTop, ∀ {s}, s ≤ p → Fits c p s := by
  filter_upwards [Digits.available c, eventually_ge_atTop 4] with p h hp s hs
  exact ⟨hp,hs,h (by omega)⟩

def gates (c : Machine) := 9*Digits.constant c+10000000000

variable (h : Fits c p s)
include h

theorem Fits.budget : Budget p (Select.slots p) := Sampling.budget (by have := h.large; omega)

theorem Fits.split : p = s+(p-s) := by have := h.short;omega

def build (A : Type) [Reg A] [Fintype A] [DecidableEq A] (h : Fits c p s)
    (t : Digits.Data) (m : ℕ) :=
  once A m h.budget (Digits.linear c t _ p s _ _ _ h.split h.ready)

theorem size (t : Digits.Data) (m : ℕ) :
    Size (build A h t m) (gates c*2^p) :=
  once_size m h.budget h.large _ le_rfl

theorem approx {a : Poly s} (ht : Recenter.Implements t.rows t.arg a d p) (hm : m ≤ 2^p) :
    Approx (build A h t m) (fun _ => (63/64)/(Calibration.eval a d)^m)
      ((12*(m:ℝ)+Select.slots p+1)/2^(2^p)) := by
  have ha : Correct t s (answers (m:=Select.slots p) (p:=p) c t s (p-s)
      (Select.cutoff p) (Select.quota p)) :=
    fun z hz i => answer_ok (r:=Select.cutoff p) c t (Digits.packed ht h.split) h.split z hz i
  exact ⟨_,once_has m h.budget _ ha,fun _ => Sampling.inverse ht h.short h.budget hm⟩

end Slot

end UnitaryQFT.Preprocessing.Wired
