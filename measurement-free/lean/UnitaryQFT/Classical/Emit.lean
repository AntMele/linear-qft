import UnitaryQFT.Classical.Binary
import Mathlib.Data.Nat.Size

/-! A bit stream transducer for an already given gate list. Its input
uses ordinary unpadded little-endian wire addresses. The machine knows
the highest wire index and prepares a reusable strip of marks. It
scans that strip forward for the first wire and backward for the second
wire. The output stack records writes in reverse chronological order.

Each transition reads a bounded number of constructors and pushes one
bit on the output stack after initialization. No transition is allowed to
extract a bit by arithmetic on a natural number, copy an entire address
or construct a fresh width strip. Input layout and final stack order
are specifications, outside the transition function. -/
namespace UnitaryQFT.Preprocessing.Emit

inductive Record where
  | h (i : List Bool)
  | t (i : List Bool)
  | cnot (i j : List Bool)

variable {n : ℕ}

def input : Gate n → Record
  | .H i => .h i.val.bits
  | .T i => .t i.val.bits
  | .CNOT i j _ => .cnot i.val.bits j.val.bits

abbrev Strip := List Unit

inductive State (n : ℕ) where
  | prepare (maxWire : List Bool) (gs : List Record) (clock : Strip)
  | next (gs : List Record) (clock : Strip) (out : List Bool)
  | opcode (b : Bool) (x y : List Bool) (gs : List Record) (clock : Strip) (out : List Bool)
  | first (x y : List Bool) (gs : List Record) (left right : Strip) (out : List Bool)
  | second (y : List Bool) (gs : List Record) (left right : Strip) (out : List Bool)

def start (gs : List (Gate n)) : State n :=
  .next (gs.map input) (List.replicate (digits n) ()) []

def done (out : List Bool) : State n := .next [] (List.replicate (digits n) ()) out

/-- The input contains the maximum wire index in binary, with a special
empty-register case when no wires exist. -/
def boot (gs : List (Gate n)) : State n :=
  if n = 0 then .next (gs.map input) [] []
  else .prepare (n-1).bits (gs.map input) []

def tick : State n → State n
  | .prepare [] gs clock => .next gs (() :: clock) []
  | .prepare (_::xs) gs clock => .prepare xs gs (() :: clock)
  | .next [] clock out => .next [] clock out
  | .next (.h i :: gs) clock out => .opcode false i [] gs clock (false :: out)
  | .next (.t i :: gs) clock out => .opcode true i [] gs clock (false :: out)
  | .next (.cnot i j :: gs) clock out => .opcode false i j gs clock (true :: out)
  | .opcode b _ _ gs [] out => .next gs [] (b :: out)
  | .opcode b x y gs (_ :: clock) out => .first x y gs clock [] (b :: out)
  | .first x y gs [] r out => .second y gs r [] (x.headI :: out)
  | .first x y gs (_ :: l) r out => .first x.tail y gs l (() :: r) (x.headI :: out)
  | .second y gs [] r out => .next gs (() :: r) (y.headI :: out)
  | .second y gs (_ :: l) r out => .second y.tail gs l (() :: r) (y.headI :: out)

def run : ℕ → State n → State n
  | 0, q => q
  | i+1, q => run i (tick q)

theorem run_add (i j : ℕ) (q : State n) : run (i+j) q = run j (run i q) := by
  induction i generalizing q with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add,run,run,ih]

private theorem atHead (x : ℕ) : x.bits.headI = (x%2 == 1) := by
  rw [←Nat.bodd_eq_bits_head,Nat.mod_two_of_bodd]
  cases x.bodd <;> rfl

private theorem dropBit (x : ℕ) : x.bits.tail = (x/2).bits := by
  rw [←Nat.div2_bits_eq_tail,Nat.div2_val]

private theorem first (d x a : ℕ) (y out : List Bool) (gs : List Record) :
    run (n:=n) (d+1)
      (.first x.bits y gs (List.replicate d ()) (List.replicate a ()) out) =
    .second y gs (List.replicate (d+a) ()) [] ((Binary.put (d+1) x []).reverse ++ out) := by
  induction d generalizing x a out with
  | zero => simp [run,tick,Binary.put,atHead]
  | succ d ih =>
    rw [run,List.replicate_succ,tick,atHead,dropBit,←List.replicate_succ,ih]
    conv_rhs => rw [Nat.succ_add,Binary.put,List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl

private theorem second (d y a : ℕ) (out : List Bool) (gs : List Record) :
    run (n:=n) (d+1)
      (.second y.bits gs (List.replicate d ()) (List.replicate a ()) out) =
    .next gs (List.replicate (d+a+1) ()) ((Binary.put (d+1) y []).reverse ++ out) := by
  induction d generalizing y a out with
  | zero => simp [run,tick,Binary.put,atHead,List.replicate_succ]
  | succ d ih =>
    rw [run,List.replicate_succ,tick,atHead,dropBit,←List.replicate_succ,ih]
    conv_rhs => rw [Nat.succ_add,Binary.put,List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl

private theorem put_append (d x : ℕ) (as bs : List Bool) :
    Binary.put d x as ++ bs = Binary.put d x (as ++ bs) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [Binary.put,List.cons_append,ih]

private theorem pair (d x y : ℕ) (b : Bool) (out : List Bool) (gs : List Record) :
    run (n:=n) (1+2*d)
      (.opcode b x.bits y.bits gs (List.replicate d ()) out) =
    .next gs (List.replicate d ())
      ((Binary.put d x (Binary.put d y [])).reverse ++ (b :: out)) := by
  rw [Nat.add_comm, run]
  cases d with
  | zero => rfl
  | succ d =>
    rw [two_mul,run_add,List.replicate_succ,tick]
    change run (n:=n) _ (run _ (.first _ _ _ _ (List.replicate 0 ()) _)) = _
    rw [first]
    change run (n:=n) _ (.second _ _ _ (List.replicate 0 ()) _) = _
    rw [Nat.add_zero d,second d y 0, ←List.append_assoc,←List.reverse_append,
      put_append,List.nil_append,Nat.add_zero,List.replicate_succ]

theorem record (g : Gate n) (gs : List Record) (out : List Bool) :
    run (n:=n) (2+2*digits n)
      (.next (input g :: gs) (List.replicate (digits n) ()) out) =
    .next gs (List.replicate (digits n) ()) ((Binary.emit g []).reverse ++ out) := by
  rw [show 2 + 2*digits n = 1+2*digits n + 1 by omega,run]
  cases g with
  | H i =>
    have h := pair (n:=n) (digits n) i.val 0 false (false::out) gs
    simpa [Binary.emit,tick,input] using h
  | T i =>
    have h := pair (n:=n) (digits n) i.val 0 true (false::out) gs
    simpa [Binary.emit,tick,input] using h
  | CNOT i j h =>
    simpa [Binary.emit,tick,input] using
      pair (n:=n) (digits n) i.val j.val false (true::out) gs

private theorem emit_append (g : Gate n) (tail : List Bool) :
    Binary.emit g [] ++ tail = Binary.emit g tail := by
  cases g <;> simp [Binary.emit,put_append]

theorem emit_all (gs : List (Gate n)) (out : List Bool) :
    run (Binary.write gs).length
      (State.next (n:=n) (gs.map input) (List.replicate (digits n) ()) out) =
      done ((Binary.write gs).reverse ++ out) := by
  induction gs generalizing out with
  | nil => rfl
  | cons g gs ih =>
    rw [Binary.size,List.length_cons,Nat.succ_mul,Nat.add_comm,run_add,
      List.map_cons,record,←Binary.size,ih,←List.append_assoc,←List.reverse_append,emit_append]
    rfl

theorem correct (gs : List (Gate n)) :
    run (Binary.write gs).length (start gs) = done (Binary.write gs).reverse := by
  simpa only [List.append_nil] using emit_all gs []

theorem combined {N C m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hn : n ≤ C*(N+m)) (gs : List (Gate n)) (hg : gs.length ≤ C*(N+m)) :
    ∃ t ≤ (C*(2+2*(C+1))*stretch 1 2) * (N*digits N + m*digits m),
      run t (start gs) = done (Binary.write gs).reverse :=
  ⟨_, Binary.combined_output_bound hN hm hn gs hg, correct gs⟩

private theorem prepare (gs : List Record) (xs : List Bool) (a : ℕ) :
    run (n:=n) (xs.length+1) (.prepare xs gs (List.replicate a ())) =
      .next gs (List.replicate (xs.length+a+1) ()) [] := by
  induction xs generalizing a with
  | nil => simp [run,tick,List.replicate_succ]
  | cons b xs ih =>
    rw [List.length_cons,run,tick,←List.replicate_succ,ih,Nat.succ_add]; rfl

private theorem width (hn : 0 < n) : digits n = (n-1).bits.length + 1 := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · rw [digits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
    have := Nat.lt_size_self (n-1)
    omega
  · have h : 1 ≤ digits n := digits_pos hn
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm] at hd
    rw [hd,Nat.add_le_add_iff_right,Nat.size_le]
    have hh : 2*n ≤ 2^digits n := Nat.le_pow_clog (by decide) _
    rw [hd,pow_succ] at hh
    omega

theorem initialize_clock (gs : List (Gate n)) :
    run (digits n) (boot gs) = start gs := by
  unfold boot start
  split
  · subst n
    simp [digits,run]
  · have hn : 0 < n := by omega
    rw [width hn]
    exact prepare _ _ 0

/-- Include the time to initialize the width strip from the highest
wire index. The gate list is supplied as input. -/
theorem serialize (gs : List (Gate n)) :
    run (digits n + (Binary.write gs).length) (boot gs) =
      done (Binary.write gs).reverse := by
  rw [run_add,initialize_clock,correct]

theorem bound {N C m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hn : n ≤ C*(N+m)) (gs : List (Gate n)) (hg : gs.length ≤ C*(N+m)) :
    ∃ t ≤ (C + C*(2+2*(C+1))*stretch 1 2) * (N*digits N + m*digits m),
      run t (boot gs) = done (Binary.write gs).reverse := by
  refine ⟨_,?_,serialize gs⟩
  rw [add_mul]
  have hw : N+m ≤ N*digits N + m*digits m :=
    Nat.add_le_add (Nat.le_mul_of_pos_right _ (digits_pos hN))
      (Nat.le_mul_of_pos_right _ (digits_pos hm))
  exact Nat.add_le_add ((digits_le _).trans (hn.trans (Nat.mul_le_mul_left _ hw)))
    (Binary.combined_output_bound hN hm hn gs hg)


/-- A rank on machine states that counts remaining transitions, including
the scan of the highest wire index. It is used only in the proof. -/
def remaining : State n → ℕ
  | .prepare xs gs l => xs.length + 1 + gs.length*(2+2*(l.length+xs.length+1))
  | .next gs l _ => gs.length*(2+2*l.length)
  | .opcode _ _ _ gs l _ => 1+2*l.length+gs.length*(2+2*l.length)
  | .first _ _ gs l r _ =>
      l.length+1 + (l.length+r.length+1) + gs.length*(2+2*(l.length+r.length+1))
  | .second _ gs l r _ =>
      l.length+1 + gs.length*(2+2*(l.length+r.length+1))

theorem tick_remaining (q : State n) : remaining (tick q) = remaining q - 1 := by
  unfold tick
  split
  all_goals first
    | solve | simp [remaining]
    | apply Nat.eq_sub_of_add_eq
      simp only [remaining,List.length_cons,List.length_nil]
      ring

theorem run_remaining (q : State n) (t : ℕ) : remaining (run t q) = remaining q - t := by
  induction t generalizing q with
  | zero => simp [run]
  | succ t ih => rw [run,ih,tick_remaining,Nat.sub_sub,add_comm 1]

/-- The first halting time is exactly the setup time plus the number
of output bits. -/
theorem first_halt (gs : List (Gate n)) (t : ℕ) :
    run t (boot gs) = done (Binary.write gs).reverse ↔
      digits n + (Binary.write gs).length ≤ t := by
  have he : remaining (boot gs) = digits n + (Binary.write gs).length := by
    rw [Binary.size,boot]
    split
    · subst n
      simp [remaining,digits]
    · simp [remaining,width (show 0 < n by omega)]
  constructor
  · intro h
    apply Nat.sub_eq_zero_iff_le.mp
    rw [←he,←run_remaining,h]
    simp [done,remaining]
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add,serialize]
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [run]; exact ih

end UnitaryQFT.Preprocessing.Emit
