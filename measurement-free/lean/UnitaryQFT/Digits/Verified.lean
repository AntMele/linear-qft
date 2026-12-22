import UnitaryQFT.Digits.Linear

/-! The signed table returned by the classical preprocessing fits the circuit, including the last, zero-padded digit of each row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


open Filter

theorem packed {t : Data} {f : Poly s} (h : Recenter.Implements t.rows t.arg f d p) (hp : p = s+w) :
    t.rows.fractional ≤ 2^w := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^s)
  rw [←pow_add,add_comm,←hp]
  exact h.packed.le

theorem verified (c : Machine) :
    ∀ᶠ p in atTop, ∀ {s w d : ℕ} {a : Poly s} (t : Data), Recenter.Implements t.rows t.arg a d p →
      p = s+w → ∃ f : Requests (Select.slots p) p → Marks (Select.slots p),
        Nonempty (Code f (constant c * 2^p)) ∧
        ∀ z, ∑ i, load (z i) ≤ 2*2^p → ∀ i, f z i = target t s (z i) := by
  filter_upwards [available c] with p hc s w d a t ht hp
  let r := Select.cutoff p
  let k := Select.quota p
  refine ⟨answers c t s w r k,⟨linear c t _ p s w r k hp (hc hp)⟩,?_⟩
  intro z hz i
  exact answer_ok (r:=r) c t (packed ht hp) hp z hz i

end Digits

end UnitaryQFT.Preprocessing.Wired
