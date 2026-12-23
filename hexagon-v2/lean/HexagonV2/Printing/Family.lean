import HexagonV2.Printing.Scheduled
import HexagonV2.Construction
import HexagonV2.Simultaneous.Optimal

/-!
# Binary output for the four numbered gate lists

The scheduled pair has simultaneous upper bounds on size, depth
and workspace. The successive pair reuses its workspace. The time
measurement begins with binary gate records for the chosen lists.
The writer does not choose the circuits or construct their schedules.
-/

namespace HexagonV2
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing
open Printing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m c k : ℕ} {e : Pos A ≃ Fin w} {V : Sq A}

theorem ParallelBounds.emission {v : Numbered w} (h : ParallelBounds v e V n m c)
    (hn : 0 < n) : Emission v.gates v.stream (limit c (n+m)) :=
  Printing.emit (by omega) h.wires v.gates h.gates

theorem AllWidths.emission {f : ParallelLists} (h : AllWidths c f) (hn : 0 < n) (m : ℕ) :
    Emission (f n m).1.gates (f n m).1.stream (limit c (n+m)) ∧
    Emission (f n m).2.gates (f n m).2.stream (limit c (n+m)) :=
  ⟨(h n m hn).1.emission hn,(h n m hn).2.emission hn⟩

namespace Printing

structure Streams (pair : Numbered n × Numbered (1+n)) (s : Listing.Output n) (k : ℕ) :
    Prop where
  plain : Emission pair.1.gates pair.1.stream k
  controlled : Emission pair.2.gates pair.2.stream k
  successive : SerialStreams s k

theorem Streams.total {p : Numbered n × Numbered (1+n)} {s : Listing.Output n}
    (h : Streams p s k) :
    (encode p.1.gates).length + (encode p.2.gates).length +
      (encode s.plain).length + (encode s.controlled).length ≤ 4*k := by
  have := h.plain.size
  have := h.controlled.size
  have := h.successive.total.1
  omega

end Printing

/-- Each stream decodes to the original gates, with all wire numbers
unchanged. With the header it also determines the total wire count.
Each takes at most K N ⌈log₂(2N)⌉ bit transitions for N = n+m. -/
theorem binary_lists :
    ∃ (c b K : ℕ) (f : ParallelLists) (short : ∀ P, Listing.Source P),
      0 < c ∧ AllWidths c f ∧ Listing.ShortGenerator short 1 (2*b) ∧
      (∀ n m : ℕ, ∀ hn : 0 < n,
        let v := Listing.build short 1 n m hn
        Streams (f n m) v (K*((n+m)*Nat.clog 2 (2*(n+m)))) ∧
        ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε → Serial v m (Listing.budget 1 (2*b)) ε) ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        SimultaneousBounds (f n (precision ε)).1 (plainWires n) (qft n) n c ε ∧
        SimultaneousBounds (f n (precision ε)).2
          (controlledWires n) (ctrl (qft n)) n c ε := by
  obtain ⟨c,f,hc,hf,hq⟩ := simultaneous Ports.restores
  obtain ⟨_,b,short,hs,hb⟩ := constructions
  let d := Listing.budget 1 (2*b)+2
  let K := factor c + factor d
  refine ⟨c,b,K,f,short,hc,hf,hs,?_,hq⟩
  intro n m hn v
  obtain ⟨hp,hu⟩ := hf.emission hn m
  have ht := ((hb n m hn _ le_rfl).2.2).streams hn
  have h₁ : factor c ≤ K := Nat.le_add_right _ _
  have h₂ : factor d ≤ K := Nat.le_add_left _ _
  exact ⟨⟨hp.mono (Nat.mul_le_mul_right _ h₁),hu.mono (Nat.mul_le_mul_right _ h₁),
    ⟨ht.plain.mono (Nat.mul_le_mul_right _ h₂),
      ht.controlled.mono (Nat.mul_le_mul_right _ h₂)⟩⟩,fun ε he => (hb n m hn ε he).2.2⟩

end HexagonV2
