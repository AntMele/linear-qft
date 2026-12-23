import HexagonV2.Uniform.Serial
import HexagonV2.Printing.Sharp

/-!
# Optimality of the lists produced by the executable generators

The search performs exact comparisons. It returns one list and its own
schedule for each target. No circuit is supplied as input to the program.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C K L N : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

def Plan.number (v : Plan w) (h : ∀ l ∈ v.layers, Legal l) : Numbered w :=
  ⟨v.aux,v.gates,v.layers,rfl,h⟩

private theorem to_bounds {v : Plan w} (hn : 0 < n) (hw : w ≤ 1+n)
    (h : ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε → v.Guarantee n m C e V ε) :
    ParallelBounds (v.number (h _ le_rfl).legal) e V n m (2*C+2) := by
  have hh := h _ le_rfl
  have hu : w + v.aux ≤ (2*C+2)*(n+m) := by
    have := hh.work
    rw [add_mul,mul_assoc]
    omega
  have hg := hh.count.trans (Nat.mul_le_mul_right (n+m) (show C ≤ 2*C+2 by omega))
  refine ⟨hu,hg,?_,fun ε he => (h ε he).accuracy,?_⟩
  · have hb : Nat.clog 2 (n+m)+1 ≤ 2*max 1 (Nat.clog 2 (n+m)) := by omega
    exact hh.depth.trans ((Nat.mul_le_mul_left C hb).trans (by ring_nf; omega))
  · simpa only [Numbered.stream,Plan.number,quasi,pow_one,digits] using
      Binary.output_bound (by omega : 0 < n+m) hu v.gates hg

/-- Two concrete programs determine the data of each numbered list.
The proof of legality is erased at run time. -/
def lists : ParallelLists := fun n m =>
  if hn : 0 < n then
    ((plain n m).number (by
       obtain ⟨_,_,_,h⟩ := verified
       exact ((h n m hn).2 _ le_rfl).1.legal),
     (controlled n m).number (by
       obtain ⟨_,_,_,h⟩ := verified
       exact ((h n m hn).2 _ le_rfl).2.1.legal))
  else
    (⟨0,[],[],rfl,by simp⟩,⟨0,[],[],rfl,by simp⟩)

theorem bounds :
    ∃ C : ℕ, 0 < C ∧ AllWidths C lists := by
  obtain ⟨c,_,_,h⟩ := verified
  refine ⟨2*c+2,by omega,?_⟩
  intro n m hn
  rw [lists,dif_pos hn]
  exact ⟨to_bounds (C:=c) hn (by omega) (fun ε he => ((h n m hn).2 ε he).1),
    to_bounds (C:=c) hn (by omega) (fun ε he => ((h n m hn).2 ε he).2.1)⟩

/-- The gate count and depth bounds on the actual generated schedules,
over the full range of errors. The search time is a separate matter. -/
theorem optimal :
    ∃ C : ℕ, 0 < C ∧ AllWidths C lists ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        SimultaneousBounds (lists n (precision ε)).1 (plainWires n) (qft n) n C ε ∧
        SimultaneousBounds (lists n (precision ε)).2
          (controlledWires n) (ctrl (qft n)) n C ε := by
  obtain ⟨C,hC,h⟩ := bounds
  refine ⟨C,hC,h,?_⟩
  intro n hn ε hp he
  obtain ⟨hu,hv⟩ := h n (precision ε) (by omega)
  exact ⟨simultaneous_of_list (Target.plain n) (Precision.ordinary hn) hn hp he hu,
    simultaneous_of_list (Target.controlled n) (Precision.controlled hn) hn hp he hv⟩
end HexagonV2.Uniform
