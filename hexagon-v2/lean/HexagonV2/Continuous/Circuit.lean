import HexagonV2.Continuous.Gates
import HexagonV2.Simultaneous.Lists

/-!
# A common schedule in both alphabets

The embedding changes the representation of each gate. It keeps all
wire numbers, layer boundaries, gate counts and the full physical
matrix. Discarding the auxiliary register gives the same channel.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- Arbitrary local gates in disjoint layers, including auxiliary wires. -/
structure Circuit (w : ℕ) where
  auxiliary : ℕ
  layers : List (List (AnyGate (w+auxiliary)))
  legal : ∀ l ∈ layers, l.Pairwise (fun i j => Disjoint i.wires j.wires)

namespace Circuit

def gates (v : Circuit w) := v.layers.flatten

def matrix (v : Circuit w) := (AnyGate.model _).eval v.gates

def pairs (v : Circuit w) := (AnyGate.model _).pairs v.gates

def channel (v : Circuit w) (e : Pos A ≃ Fin w) := dataChannel e v.matrix

/-- Only the data-channel error constrains comparison circuits. -/
def Approximates (v : Circuit w) (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) :=
  Process.diamond (v.channel e) (Process.single V) ≤ ε

theorem pairs_le (v : Circuit w) : v.pairs ≤ v.gates.length := by
  unfold pairs
  generalize v.gates = l
  induction l with
  | nil => simp [Model.pairs]
  | cons g l ih =>
    rw [Model.pairs,List.map_cons,List.sum_cons,List.length_cons,add_comm]
    exact Nat.add_le_add ih ((AnyGate.model _).pair_le g)

end Circuit

def embed (v : Numbered w) : Circuit w where
  auxiliary := v.auxiliary
  layers := v.layers.map (gates _)
  legal l hl := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact (legal_gates k).mpr (v.legal k hk)

theorem embed_injective (w : ℕ) : Function.Injective (embed (w:=w)) := by
  rintro ⟨a,g,l,ho,hl⟩ ⟨b,h,k,hp,hk⟩ he
  have hw : a = b := congrArg Circuit.auxiliary he
  subst b
  subst g
  subst h
  have hm : l.map (gates _) = k.map (gates _) := by
    unfold embed at he
    injection he
  have := (gates _).injective.list_map hm
  subst k
  rfl

theorem embed_auxiliary (v : Numbered w) : (embed v).auxiliary = v.auxiliary := rfl

theorem embed_gates (v : Numbered w) : (embed v).gates = gates _ v.gates := by
  change (v.layers.map (List.map (gate _))).flatten = v.gates.map (gate _)
  rw [← List.map_flatten,v.order]

theorem embed_length (v : Numbered w) : (embed v).gates.length = v.gates.length := by
  rw [embed_gates,gates_length]

theorem embed_depth (v : Numbered w) : (embed v).layers.length = v.layers.length :=
  List.length_map _

theorem embed_layers (v : Numbered w) :
    (embed v).layers.map List.length = v.layers.map List.length := by
  rw [embed,List.map_map]
  exact List.map_congr_left (fun l _ => gates_length l)

theorem embed_supports (v : Numbered w) :
    (embed v).gates.map AnyGate.wires = v.gates.map touches := by
  rw [embed_gates]
  change ((v.gates.map (gate _)).map _) = _
  rw [List.map_map]; rfl

theorem embed_pairs (v : Numbered w) : (embed v).pairs = (discreteModel _).pairs v.gates := by
  rw [Circuit.pairs,embed_gates]
  exact gate_counts v.gates

theorem embed_matrix (v : Numbered w) : (embed v).matrix = run v.gates := by
  rw [Circuit.matrix,embed_gates]
  exact run_gates v.gates

theorem embed_channel (v : Numbered w) (e : Pos A ≃ Fin w) :
    (embed v).channel e = output v.gates e := by
  rw [Circuit.channel,embed_matrix]
  rfl

theorem embed_approximates {v : Numbered w} (h : Meets v.gates e V ε) :
    (embed v).Approximates e V ε := by
  rw [Circuit.Approximates,embed_channel]
  exact h.diamond

end HexagonV2.Continuous
