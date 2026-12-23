import HexagonV2.Printing.Capacity
import HexagonV2.Printing.Family
import HexagonV2.Main

/-!
# Optimal output length for explicit shallow circuits

We use the existing two addresses of fixed width per gate. Even if
a competing compiler uses fewer auxiliary wires, its depth bound
forces each address to have logarithmic length. The lower bound
applies to the payload alone and the upper bound includes the header.
-/

namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C K L N : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

namespace Printing

theorem bit_lower (C d : ℕ) :
    ∃ B : ℕ, ∀ {N w : ℕ} (gs : List (Gate w)), 0 < N → N ≤ 3*gs.length →
      Scheduled gs (C*digits N^d) → N*digits N ≤ B*(Binary.write gs).length := by
  obtain ⟨K,hK⟩ := address_bound (3*C) d
  refine ⟨3*K,?_⟩
  intro N w gs hN hg hs
  have hw : N ≤ 3*C*digits N^d*w :=
    hg.trans ((Nat.mul_le_mul_left 3 hs.capacity).trans_eq (by ring))
  rw [Binary.size]
  calc
    _ ≤ 3*gs.length*(K*digits w) := Nat.mul_le_mul hg (hK hN hw)
    _ = 3*K*(gs.length*digits w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

/-- This lower bound applies to any compiler using the same fixed-width
instruction format, regardless of how the circuit is obtained. -/
theorem competing (C d : ℕ) :
    ∃ B : ℕ, ∀ {A : Type} [Reg A] [Fintype A] [DecidableEq A]
      {w n a k : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ},
      0 < n → Optimal e V n k ε → ∀ gs : List (Gate (w+a)),
        Process.diamond (output gs e) (Process.single V) ≤ ε →
        Scheduled gs (C*digits (n+precision ε)^d) →
        (n+precision ε)*digits (n+precision ε) ≤ B*(Binary.write gs).length := by
  obtain ⟨B,hB⟩ := bit_lower C d
  refine ⟨B,?_⟩
  intro A _ _ _ w n a k e V ε hn ho gs he hs
  exact hB gs (by omega) (ho.lower.trans (Nat.mul_le_mul_left _ (minimum_le_list he))) hs

/-- The selected lists have both a sharp output length and a sharp
writing time, starting from the wire addresses of the chosen gates. -/
structure Sharp (v : Numbered w) (N B K : ℕ) : Prop where
  lower : N*digits N ≤ B*v.stream.length
  writer : Emission v.gates v.stream (K*(N*digits N))

theorem Sharp.steps {v : Numbered w} (h : Sharp v N L K) (t : ℕ)
    (ht : Writer.run t (Writer.boot v.gates) = Writer.done (encode v.gates).reverse) :
    N*digits N ≤ L*t := by
  apply h.lower.trans
  apply Nat.mul_le_mul_left
  rw [h.writer.payload_eq]
  exact le_trans (Nat.le_add_left _ (header (w+v.auxiliary)).length)
    (by simpa only [encode,List.length_append] using (h.writer.time t).mp ht)

theorem optimal_output :
    ∃ (C B K : ℕ) (f : ParallelLists), AllWidths C f ∧
      ∀ n m : ℕ, 4 ≤ n → 0 < m →
        (Sharp (f n m).1 (n+m) B K ∧ Sharp (f n m).2 (n+m) B K) ∧
        DyadicBounds (f n m).1 (plainWires n) (qft n) n m C ∧
        DyadicBounds (f n m).2 (controlledWires n) (ctrl (qft n)) n m C := by
  obtain ⟨C,f,_,hf,hd⟩ := dyadic_resources
  obtain ⟨B,hB⟩ := bit_lower C 1
  refine ⟨C,B,factor C,f,hf,?_⟩
  intro n m hn hm
  obtain ⟨hp,hc⟩ := hd n m hn hm
  have both {A : Type} [Reg A] [Fintype A] [DecidableEq A]
      {w : ℕ} {v : Numbered w} {e : Pos A ≃ Fin w} {V : Sq A}
      (h : DyadicBounds v e V n m C) : Sharp v (n+m) B (factor C) := by
    have hg := h.optimal.gates.lower.trans (Nat.mul_le_mul_left 3 h.gates.2.1)
    rw [dyadic_precision] at hg
    have hs : Scheduled v.gates (C*digits (n+m)^1) := by
      rw [pow_one]
      exact ⟨_,v.order,v.legal,h.depth.2.2.trans
        (Nat.mul_le_mul_left C (Nat.clog_mono_right _ (by omega)))⟩
    exact ⟨hB _ (by omega) hg hs,emit (by omega) h.wires _ h.gates.2.2⟩
  exact ⟨⟨both hp,both hc⟩,hp,hc⟩

end Printing
end HexagonV2
