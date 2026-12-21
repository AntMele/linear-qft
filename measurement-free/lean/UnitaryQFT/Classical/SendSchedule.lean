import UnitaryQFT.Classical.TranslateGate
import UnitaryQFT.Classical.Schedule

/-! Emit all local gates and repeated calls from an interval schedule.
The algorithm sees only the intervals. The embeddings in Step specify
which physical gates the output must represent. -/
namespace UnitaryQFT.Preprocessing.Schedule
open Translate

variable {n N k : ℕ}

theorem put_append (d i : ℕ) (xs ys : List Bool) :
    Binary.put d i xs ++ ys = Binary.put d i (xs ++ ys) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [Binary.put, List.cons_append, ih]

theorem emit_append (g : Gate n) (xs : List Bool) :
    Binary.emit g [] ++ xs = Binary.emit g xs := by
  cases g <;> simp only [Binary.emit, List.cons_append, put_append, List.nil_append]

theorem write_append (gs hs : List (Gate n)) :
    Binary.write (gs ++ hs) = Binary.write gs ++ Binary.write hs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.cons_append,show Binary.write (g :: (gs ++ hs)) =
      Binary.emit g (Binary.write (gs ++ hs)) from rfl,ih]
    change _ = Binary.emit g (Binary.write gs) ++ _
    rw [← emit_append, ← emit_append g (Binary.write gs), List.append_assoc]

def transmit (N : ℕ) (L : Layout) : List (Gate n) → List Bool × ℕ
  | [] => ([],0)
  | g::gs =>
    let x := send N L g
    let y := transmit N L gs
    (x.1 ++ y.1, x.2 + y.2)

theorem transmit_eq (hN : 0 < N) {e : Fin n ↪ Fin N} {L : Layout}
    (h : Maps e L) (gs : List (Gate n)) :
    (transmit N L gs).1 = Binary.write (gs.map (Gate.relocate e)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [transmit, send_eq hN h, ih, emit_append, List.map_cons]
    rfl

theorem transmit_cost (hN : 0 < N) {L : Layout} (hk : L.length ≤ k) (gs : List (Gate n)) :
    (transmit N L gs).2 ≤ gs.length * (64 * (k+1) * digits N) := by
  induction gs with
  | nil => simp [transmit]
  | cons g gs ih =>
    rw [transmit, List.length_cons, Nat.succ_mul, add_comm (gs.length * _)]
    exact Nat.add_le_add ((send_cost hN L g).trans (by gcongr)) ih

inductive Packet (N : ℕ) where
  | gate (g : Gate N)
  | fwd (L : Layout)
  | inv (L : Layout)

inductive Describes (k : ℕ) : Packet N → Step n N → Prop where
  | gate (g : Gate N) : Describes k (.gate g) (.localGate g)
  | fwd {e L} : Maps e L → L.length ≤ k → Describes k (.fwd L) (.forward e)
  | inv {e L} : Maps e L → L.length ≤ k → Describes k (.inv L) (.backward e)

def single (gs : List (Gate n)) : Packet N → List Bool × ℕ
  | .gate g => send N [] g
  | .fwd L => transmit N L gs
  | .inv L => transmit N L (Binary.backwards gs)

def deliver (gs : List (Gate n)) : List (Packet N) → List Bool × ℕ
  | [] => ([],0)
  | u::us =>
    let x := single gs u
    let y := deliver gs us
    (x.1 ++ y.1, x.2 + y.2)

private theorem identity (N : ℕ) : Maps (Function.Embedding.refl (Fin N)) [] := by
  constructor
  · simp [Fits]
  · intro i
    rfl

theorem single_eq (hN : 0 < N) (gs : List (Gate n)) {p : Packet N} {s : Step n N}
    (h : Describes k p s) : (single gs p).1 = Binary.write (expand gs s) := by
  cases h with
  | gate g =>
    rw [single, send_eq hN (identity N)]
    cases g <;> rfl
  | fwd h _ => exact transmit_eq hN h _
  | inv h _ => exact transmit_eq hN h _

theorem single_cost (hN : 0 < N) (gs : List (Gate n)) {p : Packet N} {s : Step n N}
    (h : Describes k p s) :
    (single gs p).2 ≤ (expand gs s).length * (64 * (k+1) * digits N) := by
  cases h with
  | gate g =>
    simp only [single, expand, List.length_cons,List.length_nil]
    exact (send_cost hN [] g).trans (by simp; nlinarith)
  | fwd _ hk | inv _ hk =>
    simp only [single, expand,List.length_map]
    exact transmit_cost hN hk _

theorem deliver_spec (hN : 0 < N) (gs : List (Gate n)) {ps : List (Packet N)}
    {ss : List (Step n N)} (h : List.Forall₂ (Describes k) ps ss) :
    (deliver gs ps).1 = Binary.write (compile gs ss) ∧
    (deliver gs ps).2 ≤ (compile gs ss).length * (64 * (k+1) * digits N) := by
  induction h with
  | nil => simp [deliver,compile,Binary.write]
  | @cons p s ps ss hs _ ih =>
    rw [deliver,show compile gs (s::ss) = expand gs s ++ compile gs ss from rfl,
      write_append,List.length_append,add_mul]
    exact ⟨congrArg₂ List.append (single_eq hN gs hs) ih.1,
      Nat.add_le_add (single_cost hN gs hs) ih.2⟩

theorem deliver_correct (hN : 0 < N) (gs : List (Gate n)) {ps : List (Packet N)}
    {ss : List (Step n N)} (h : List.Forall₂ (Describes k) ps ss) :
    ∃ ys : List (Gate N), Binary.decode N (deliver gs ps).1 = some ys ∧
      run ys = execute (run gs) ss := by
  refine ⟨compile gs ss, ?_, correct _ _⟩
  rw [(deliver_spec hN gs h).1,Binary.decode_write]

end UnitaryQFT.Preprocessing.Schedule
