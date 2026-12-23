import HexagonV2.Printing.Cost
import HexagonV2.Gates.Optimal

/-!
# Printing the ordinary and controlled successive circuits

Both streams refer to the instructions of the supplied list. The
auxiliary qubits and the extra wire for the controlled expansion are
included when choosing the widths of the binary addresses.
-/

namespace HexagonV2
open UnitaryQFT.Preprocessing

variable {n m c k : ℕ} {v : Listing.Output n} {ε : ℝ}

namespace Printing

structure SerialStreams (v : Listing.Output n) (k : ℕ) : Prop where
  plain : Emission v.plain v.streams.1 k
  controlled : Emission v.controlled v.streams.2 k

theorem SerialStreams.total (h : SerialStreams v k) :
    (encode v.plain).length + (encode v.controlled).length ≤ 2*k ∧
    Listing.serialize v.plain + Listing.serialize v.controlled ≤ 2*k ∧
    v.streams.1.length + v.streams.2.length ≤ 2*k := by
  rw [two_mul]
  exact ⟨Nat.add_le_add h.plain.size h.controlled.size,
    Nat.add_le_add h.plain.payloadBound h.controlled.payloadBound,
    Nat.add_le_add h.plain.length h.controlled.length⟩

end Printing

open Printing

theorem Serial.streams (h : Serial v m c ε) (hn : 0 < n) :
    SerialStreams v (limit (c+2) (n+m)) := by
  have hw : v.workBits+1 ≤ c*(n+m) :=
    h.space.trans (Nat.mul_le_mul_left c (by have := digits_le n; unfold digits at this; omega))
  have hg : c*(n+m) ≤ (c+2)*(n+m) := Nat.mul_le_mul_right _ (by omega)
  exact ⟨Printing.emit (by omega) (by rw [add_mul]; omega) _ (h.gates.trans hg),
    Printing.emit (by omega) (by rw [add_mul]; omega) _ (h.controlGates.trans hg)⟩

/-- The complexity bound begins with binary gate records. It applies
at every precision and is independent of the choice of error tolerance. -/
theorem serial_streams :
    ∃ (c : ℕ) (gen : ∀ n : ℕ, ℕ → 0 < n → Listing.Output n),
      ∀ n m : ℕ, ∀ hn : 0 < n,
        SerialStreams (gen n m hn) (limit (c+2) (n+m)) ∧
        ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε → Serial (gen n m hn) m c ε := by
  obtain ⟨c,gen,h⟩ := serial_generator
  exact ⟨c,gen,fun n m hn => ⟨(h n m hn _ le_rfl).streams hn,h n m hn⟩⟩

end HexagonV2
