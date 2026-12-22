import UnitaryQFT.Payment.Ratio
import UnitaryQFT.Multiplicity.Generate
import UnitaryQFT.Distant.Generate

/-! The two passes retain a common list of indices, digits and multiplicities. Only the input pass needs the independent bits used to check the remaining charge. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

structure Ready (c : Compact.Machine) (p : ℕ) : Prop where
  plan : Aligned.Ready c p
  digits : Circle.Ready c (Select.slots p) (p+5)
  precision : Quotients.taps c ≤ p

open Filter in
theorem available (c : Compact.Machine) : ∀ᶠ p in atTop, Ready c p := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Circle.available c)
  filter_upwards [Aligned.ready c,eventually_ge_atTop n,eventually_ge_atTop (Quotients.taps c)]
    with p h hp ht
  exact ⟨h,hn (p+5) (by omega) (Select.slots_pos p)
    (Circle.slots_larger (le_trans (by decide) h.large)),ht⟩

abbrev Readout (c : Compact.Machine) (p : ℕ) := Data c p × Angles p
abbrev WithCoins (c : Compact.Machine) (p : ℕ) := Readout c p × Checks.Random p
def anglePins (p : ℕ) := arr (wordOrder (p+5)) (Select.slots p)
def inputPins (c : Compact.Machine) (p : ℕ) := joinOrder (dataOrder c p) (anglePins p)
def requestPins (p : ℕ) := joinOrder (wordOrder (Slot.width (p+5))) (anglePins p)
def choicePins (p : ℕ) := Multiplicity.coinsPins (Aligned.groupsOf p) (Select.slots p) p
def extraPins (c : Compact.Machine) (p : ℕ) := joinOrder (labelOrder c p) (anglePins p)
def samplePins (c : Compact.Machine) (p : ℕ) := joinOrder (choicePins p) (extraPins c p)
def tagPins (c : Compact.Machine) (p : ℕ) := joinOrder (wordOrder 3) (samplePins c p)
def choiceWidth (p : ℕ) :=
  p+Aligned.groupsOf p*p + Aligned.groupsOf p*p + Select.slots p*p
def inputWidth (c : Compact.Machine) (p : ℕ) :=
  dataWidth c p + Select.slots p*(p+5)
def tagWidth (c : Compact.Machine) (p : ℕ) :=
  3 + (choiceWidth p + (labelWidth c p + Select.slots p*(p+5)))

theorem angle_le (h : Aligned.Ready c p) : Select.slots p*(p+5) ≤ 7*2^p := by
  have := Select.slots_space p
  have := h.counts.size.limit
  rw [mul_add]
  omega

theorem choice_le (h : Aligned.Ready c p) : choiceWidth p ≤ 7*2^p := by
  have := count_le h
  have := Nat.lt_two_pow_self (n:=p)
  have := Select.slots_space p
  unfold choiceWidth
  omega

theorem input_le (h : Aligned.Ready c p) : inputWidth c p ≤ (18+Checks.factor c)*2^p := by
  have ht := data_le h
  have := angle_le h
  unfold inputWidth
  rw [add_mul] at ht ⊢
  omega

theorem tag_le (h : Aligned.Ready c p) : tagWidth c p ≤ (17+Checks.factor c)*2^p := by
  have := choice_le h
  have := label_le h
  have := angle_le h
  have := Nat.lt_two_pow_self (n:=p)
  unfold tagWidth
  rw [add_mul]
  omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
