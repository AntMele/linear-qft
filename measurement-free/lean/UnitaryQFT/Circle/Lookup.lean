import UnitaryQFT.Circle.Digits

/-! Use the short table for common positions. A bound on the sum of all the positions limits the number of requests that need the full table. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Circle

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}

open Calibration Select


def response (c : Compact.Machine) (z : Fin m → Word p) :=
  Digits.answers c (table p) p 0 (cutoff p) (quota p) (asCells z)

theorem response_ok (c : Compact.Machine) {z : Fin m → Word p}
    (h : ∑ i, (z i).val ≤ 2*2^p) (i : Fin m) : response c z i = digit (z i) := by
  have hw : (table p).rows.fractional ≤ 2^0 := by simp [table]
  have he : ∑ i, Digits.load (asCells z i) ≤ 2*2^p := by
    simpa [Digits.load,asCells,cell] using h
  exact (Digits.answer_ok (r:=cutoff p) c _ hw (by simp) (asCells z) he i).trans (at_cell (z i))

abbrev Ready (c : Compact.Machine) (m p : ℕ) :=
  Select.Ready c m (3+(p+0)) (3+(cutoff p+cutoff p)) (quota p)

open Filter

theorem available (c : Compact.Machine) :
    ∀ᶠ p in atTop, ∀ {m}, 0 < m → m ≤ slots p → Ready c m p := by
  filter_upwards [Digits.available c] with p hp m hm hs
  have hr := hp (s:=p) (w:=0) rfl
  exact ⟨by omega,(Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _)).trans hr.size,
    hr.limit,hr.short,hr.pad⟩

def price (c : Compact.Machine) := 300+Digits.constant c

def lookup (h : Ready c m p) : Code (response (m:=m) (p:=p) c) (price c*2^p) := by
  let d := Digits.linear c (table p) m p p 0 (cutoff p) (quota p) rfl h
  refine ((loadCode m p).thenDo (arr (Digits.cellOrder p) m) d).weaken ?_
  have hi := h.size
  rw [pow_add,add_zero] at hi
  unfold price
  ring_nf at hi ⊢
  omega

end Circle

end UnitaryQFT.Preprocessing.Wired
