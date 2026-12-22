import HexagonV2.Switch.List

/-!
# One gate list and one schedule per target

A circuit specifies every wire of every instruction. The layers certify
the order of this same list and disjointness within a layer. Choosing the
circuits at the dyadic tolerance lets us reuse them for every larger
error tolerance. The size estimate for a binary encoding concerns
output length alone.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

/-- The first w wires carry the input, including a control when present. -/
structure Numbered (w : ℕ) where
  auxiliary : ℕ
  gates : List (Gate (w+auxiliary))
  layers : List (List (Gate (w+auxiliary)))
  order : layers.flatten = gates
  legal : ∀ layer ∈ layers, Legal layer

namespace Numbered

def stream (v : Numbered w) := Binary.write v.gates

theorem decode (v : Numbered w) :
    Binary.decode (w+v.auxiliary) v.stream = some v.gates :=
  Binary.decode_write _

theorem scheduled (v : Numbered w) : Scheduled v.gates v.layers.length :=
  ⟨v.layers,v.order,v.legal,le_rfl⟩

private def empty (w : ℕ) : Numbered w := ⟨0,[],[],rfl,by simp⟩

end Numbered

/-- All four bounds refer to v. The maximum in the depth bound accounts
for the one-qubit case with zero bits of requested precision. -/
structure ParallelBounds (v : Numbered w) (e : Pos A ≃ Fin w) (V : Sq A) (n m C : ℕ) :
    Prop where
  wires : w + v.auxiliary ≤ C * (n+m)
  gates : v.gates.length ≤ C * (n+m)
  depth : v.layers.length ≤ C * max 1 (Nat.clog 2 (n+m))
  accuracy : ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε → Meets v.gates e V ε
  bits : v.stream.length ≤ C * (2+2*(C+1)) * ((n+m) * Nat.clog 2 (2*(n+m)))

theorem ParallelBounds.space {v : Numbered w} (hv : ParallelBounds v e V n m C) :
    v.auxiliary ≤ C * (n+m) := (Nat.le_add_left _ _).trans hv.wires

theorem ParallelBounds.sharp {v : Numbered w} (hv : ParallelBounds v e V n m C)
    (hn : 2 ≤ n+m) : v.layers.length ≤ C * Nat.clog 2 (n+m) := by
  simpa only [max_eq_right (show 1 ≤ Nat.clog 2 (n+m) from Nat.clog_pos (by decide) hn)]
    using hv.depth

private theorem from_printed {c : ℕ} (hn : 0 < n) (hw : w ≤ n+1)
    (h : Switch.Printed c n m e V (1/(2:ℝ)^m)) :
    ∃ v : Numbered w, ParallelBounds v e V n m (2*c+2) := by
  obtain ⟨a,l,ha,hg,⟨layers,ho,hl,hd⟩,he⟩ := h
  have ht : w+a ≤ (2*c+2)*(n+m) := by rw [add_mul,mul_assoc]; omega
  have hc : l.length ≤ (2*c+2)*(n+m) :=
    hg.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨⟨a,l,layers,ho,hl⟩,ht,hc,?_,?_,?_⟩
  · have hh : Nat.clog 2 (n+m)+1 ≤ 2 * max 1 (Nat.clog 2 (n+m)) := by omega
    exact hd.trans ((Nat.mul_le_mul_left c hh).trans (by ring_nf; omega))
  · intro ε hε
    exact ⟨he.joint.trans (by gcongr),he.tp,he.diamond.trans hε⟩
  · simpa only [Numbered.stream,quasi,pow_one,digits] using
      Binary.output_bound (by omega : 0 < n+m) ht l hc

/-- A pair of scheduled lists indexed only by input width and precision. -/
abbrev ParallelLists := ∀ n : ℕ, ℕ → Numbered n × Numbered (1+n)

/-- All n ≥ 1 and m ≥ 0 are covered. At each pair of integer parameters
the lists are fixed before the choice of real error tolerance. -/
def AllWidths (C : ℕ) (f : ParallelLists) : Prop :=
  ∀ n m : ℕ, 0 < n →
    ParallelBounds (f n m).1 (plainWires n) (qft n) n m C ∧
    ParallelBounds (f n m).2 (controlledWires n) (ctrl (qft n)) n m C

theorem parallel_lists (h : Frame.Restores) :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f := by
  obtain ⟨c,hc⟩ := Switch.controlled_lists (Frame.all_widths (Frame.one_block h))
  have hh (n m : ℕ) : ∃ v : Numbered n × Numbered (1+n), 0 < n →
      ParallelBounds v.1 (plainWires n) (qft n) n m (2*c+2) ∧
      ParallelBounds v.2 (controlledWires n) (ctrl (qft n)) n m (2*c+2) := by
    by_cases hn : 0 < n
    · obtain ⟨hp,hq⟩ := hc n m hn _ le_rfl
      obtain ⟨v,hv⟩ := from_printed hn (by omega) hp
      obtain ⟨u,hu⟩ := from_printed hn (by omega) hq
      exact ⟨(v,u),fun _ => ⟨hv,hu⟩⟩
    · exact ⟨(Numbered.empty _,Numbered.empty _),fun h => (hn h).elim⟩
  choose f hf using hh
  exact ⟨2*c+2,f,by omega,hf⟩

end HexagonV2
