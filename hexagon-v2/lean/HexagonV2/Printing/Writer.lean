import HexagonV2.Printing.Packet

/-!
# A writer for the complete stream

The input consists of the highest wire and the gate records, with
binary addresses already on the input tape. The writer emits a
header while making the strip of marks required by the gate writer.
Each step examines a bounded number of constructors. Only the input
specification uses arithmetic on the numbered list.
-/

namespace HexagonV2.Printing
open UnitaryQFT.Preprocessing

variable {w n m a b c N t : ℕ}

namespace Writer

inductive State (w : ℕ) where
  | start (top : Option (List Bool)) (gs : List Emit.Record)
  | lead (xs : List Bool) (gs : List Emit.Record) (clock : Emit.Strip) (out : List Bool)
  | bit (x : Bool) (xs : List Bool) (gs : List Emit.Record) (clock : Emit.Strip) (out : List Bool)
  | body (core : Emit.State w)

/-- Input convention for an already numbered circuit. -/
def boot (gs : List (Gate w)) : State w := .start (highest w) (gs.map Emit.input)

def done (out : List Bool) : State w := .body (Emit.done out)

def tick : State w → State w
  | .start none gs => .body (.next gs [] [false])
  | .start (some xs) gs => .lead xs gs [] [true]
  | .lead [] gs clock out => .body (.next gs (() :: clock) (false :: out))
  | .lead (x :: xs) gs clock out => .bit x xs gs clock (true :: out)
  | .bit x xs gs clock out => .lead xs gs (() :: clock) (x :: out)
  | .body core => .body (Emit.tick core)

def run : ℕ → State w → State w
  | 0, q => q
  | i+1, q => run i (tick q)

theorem run_add (i j : ℕ) (q : State w) : run (i+j) q = run j (run i q) := by
  induction i generalizing q with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add,run,run,ih]

theorem run_body (t : ℕ) (core : Emit.State w) :
    run t (.body core) = .body (Emit.run t core) := by
  induction t generalizing core with
  | zero => rfl
  | succ t ih => rw [run,tick,ih,Emit.run]

private theorem prepare (xs out : List Bool) (gs : List Emit.Record) (k : ℕ) :
    run (w:=w) (mark xs).length (.lead xs gs (List.replicate k ()) out) =
      .body (.next gs (List.replicate (k+xs.length+1) ()) ((mark xs).reverse ++ out)) := by
  induction xs generalizing out k with
  | nil => simp [mark,run,tick,List.replicate_succ]
  | cons x xs ih =>
    rw [mark,List.length_cons,List.length_cons,run,tick,run,tick,← List.replicate_succ,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show k+1+xs.length = k+(xs.length+1) by omega]
    rfl

theorem write_header (gs : List (Gate w)) :
    run (header w).length (boot gs) =
      .body (.next (gs.map Emit.input) (List.replicate (digits w) ()) (header w).reverse) := by
  cases w with
  | zero => simp [header,highest,boot,run,tick,digits]
  | succ k =>
    rw [header,highest,boot,highest,List.length_cons,run,tick,digits_succ]
    simpa only [List.replicate_zero,zero_add,List.reverse_cons] using
      prepare (w:=k+1) k.bits [true] (gs.map Emit.input) 0

/-- Each output bit, including each bit of the width header, uses one
transition. The output stack records writes most recent first. -/
theorem write (gs : List (Gate w)) :
    run (encode gs).length (boot gs) = done (encode gs).reverse := by
  rw [encode,List.length_append,run_add,write_header,run_body,Emit.emit_all,List.reverse_append]
  rfl

def count : State w → ℕ
  | .start .. => 0
  | .lead _ _ _ out | .bit _ _ _ _ out => out.length
  | .body (.prepare ..) => 0
  | .body (.next _ _ out) | .body (.opcode _ _ _ _ _ out)
  | .body (.first _ _ _ _ _ out) | .body (.second _ _ _ _ out) => out.length

private theorem next_count (s : Emit.State w) :
    count (.body (Emit.tick s)) ≤ count (.body s) + 1 := by
  unfold Emit.tick
  split <;> simp [count]

theorem tick_count (s : State w) : count (tick s) ≤ count s + 1 := by
  unfold tick
  split <;> first | exact next_count _ | simp [count]

theorem run_count (t : ℕ) (s : State w) : count (run t s) ≤ count s + t := by
  induction t generalizing s with
  | zero => simp [run]
  | succ t ih =>
    rw [run]
    exact (ih _).trans (by have := tick_count s; omega)

private theorem stationary (t : ℕ) (out : List Bool) :
    run (w:=w) t (done out) = done out := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run]; exact ih

theorem first_halt (gs : List (Gate w)) (t : ℕ) :
    run t (boot gs) = done (encode gs).reverse ↔ (encode gs).length ≤ t := by
  constructor
  · intro h
    have hc := run_count t (boot gs)
    rw [h] at hc
    simpa [done,Emit.done,count,boot] using hc
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add,write,stationary]

/-- This predicate checks only the control state and whether a further
instruction is waiting. The running machine never has to compute an
output length or compare the output against an expected string. -/
def halted : State w → Bool
  | .body (.next [] _ _) => true
  | _ => false

private theorem fixed {s : State w} (hs : halted s = true) (t : ℕ) : run t s = s := by
  have he : tick s = s := by
    unfold halted at hs
    split at hs
    · rfl
    · contradiction
  induction t with
  | zero => rfl
  | succ t ih => rw [run,he,ih]

theorem halted_iff (gs : List (Gate w)) (t : ℕ) :
    halted (run t (boot gs)) = true ↔ (encode gs).length ≤ t := by
  rw [← first_halt]
  constructor
  · intro h
    have hh := (first_halt gs (t + (encode gs).length)).mpr (Nat.le_add_left _ _)
    rwa [run_add,fixed h] at hh
  · intro h
    rw [h]
    rfl

end Writer

end HexagonV2.Printing
