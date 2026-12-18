import LinearQFT.Control.Graph

/-!
Preprocessing from n alone. The table lookup for the dimensions after
the search is shared with the table builder. The two ceiling divisions
can be carried out by repeated subtraction.
-/

noncomputable section
namespace LinearQFT.Control
open Uniform Factory Scaling Assembly Blocks

structure Header where
  graph : GraphProgram
  degree : ℕ
  threshold : ℕ
  field : ℕ

namespace Header

variable (H : Header)

def bound (n : ℕ) := H.threshold * bits n
def width (n : ℕ) := H.field * bits n

def boot (n : ℕ) : State :=
  prepare (H.width n) (H.graph.table (H.bound n)) n (block H.degree n)
    (H.graph.size (H.bound n))

/-- In addition to building the table, count the two divisions with
their full fuel and the cost of obtaining lengths and multiplying them
by fixed integer constants. -/
def scalar (H : Header) :=
  64*(H.degree+8+H.threshold+H.field+H.graph.first+H.graph.ratio+8)

def steps (n : ℕ) :=
  H.scalar*(bits n+1)+16*(n+copies (countUp (block H.degree n) n n)+2)

def work (n : ℕ) := H.graph.time (H.bound n)

theorem steps_le {n : ℕ} (hn : 0 < n) :
    H.steps n ≤ (3*H.scalar+80)*n := by
  have hb := block_pos H.degree hn
  rw [steps,countUp_eq hb le_rfl,copies]
  have he := divide_le n hb
  have hu := bit_length n
  have h : bits n+1 ≤ 3*n := by omega
  have ht := Nat.mul_le_mul_left H.scalar h
  nlinarith [Nat.sub_le (2*divide n (block H.degree n)) 1]

variable (S : Setup) (E : Decoder.Explicit S.family) (d : ℕ)

def ofSetup : Header :=
  ⟨GraphProgram.fromFamily E,d,thresholdFactor S d,wordFactor S d⟩

theorem state_eq {n : ℕ} (hn : 0 < n) :
    (ofSetup S E d).boot n =
      initial (fieldWidth S d n) (E.tables (thresholdBits S d n)) n (block d n) (rowCount S d n)
        (divide n (block d n)) (divide (requests d n) (2*rowCount S d n)) := by
  let t := thresholdBits S d n
  change prepare (fieldWidth S d n) ((GraphProgram.fromFamily E).table t) n (block d n)
    ((GraphProgram.fromFamily E).size t) = _
  rw [GraphProgram.table_eq,GraphProgram.size_eq]
  exact prepare_eq _ _ _ _ _ (block_pos d hn) (rows_pos S d n)

theorem work_eq (n : ℕ) :
    (ofSetup S E d).work n = E.graphTime (thresholdBits S d n) :=
  GraphProgram.time_eq _ _

theorem work_le {n : ℕ} (hn : 0 < n) (h2 : bits n ^ 2 ≤ n)
    (he : bits n ^ (E.polyDegree+1) ≤ n) :
    (ofSetup S E d).work n ≤ classicalFactor E (factor S d) * n * bits (bits n) := by
  rw [work_eq]
  exact (Nat.le_add_right _ _).trans (graph_and_decoder (d := d) S E hn h2 he)

end Header
end LinearQFT.Control
