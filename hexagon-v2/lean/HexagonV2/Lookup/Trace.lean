import HexagonV2.Lookup.Budget

/-!
# Checking all the layers at once

The guessed state at time zero must be the input. Every later state
must result from one known layer applied to the preceding state.
These constraints have a unique solution, including for the empty
network.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev States (A : Type) (n m : ℕ) := Fin (m+1) → Table A n

def trace (ls : Layers A n b) (x : Table A n) : States A n ls.length :=
  fun i => execute (ls.take i.val) x

def advance (ls : Layers A n b) (z : Table A n × States A n ls.length) :
    States A n ls.length :=
  Fin.cons (α:=fun _ => Table A n) z.1 (fun i => (ls.get i).act (z.2 i.castSucc))

omit [Fintype A] in
@[simp] theorem trace_zero (ls : Layers A n b) (x : Table A n) : trace ls x 0 = x := by
  simp [trace]

omit [Fintype A] in
@[simp] theorem trace_last (ls : Layers A n b) (x : Table A n) :
    trace ls x (Fin.last ls.length) = execute ls x := by simp [trace]

omit [Fintype A] in
theorem trace_succ (ls : Layers A n b) (x : Table A n) (i : Fin ls.length) :
    trace ls x i.succ = (ls.get i).act (trace ls x i.castSucc) := by
  simp only [trace,Fin.val_succ,List.take_succ_eq_append_getElem i.isLt,
    List.get_eq_getElem,execute_append,execute_cons,execute_nil]
  rfl

omit [Fintype A] in
theorem trace_iff (ls : Layers A n b) (x : Table A n) (y : States A n ls.length) :
    advance ls (x,y) = y ↔ y = trace ls x := by
  constructor
  · intro h
    funext j
    induction j using Fin.induction with
    | zero => simpa [advance] using congrFun h.symm 0
    | succ i ih =>
      rw [trace_succ,← ih]
      simpa only [advance,Fin.cons_succ] using congrFun h.symm i.succ
  · rintro rfl
    funext j
    cases j using Fin.cases with
    | zero => simp [advance]
    | succ i => simp only [advance,Fin.cons_succ,trace_succ]

omit [Fintype A] in
theorem trace_perm (ls : Layers A n b) (x : Table A n) (i : Fin (ls.length+1)) :
    Permutes x (trace ls x i) := execute_perm (ls.take i.val) x

omit [Fintype A] [DecidableEq A] in
theorem width_table (A : Type) [Reg A] (n : ℕ) :
    width (Table A n) = n*(width A+1) := by
  simp [Table,Cell,add_comm]

omit [Fintype A] [DecidableEq A] in
theorem width_states (A : Type) [Reg A] (n m : ℕ) :
    width (States A n m) = (m+1)*n*(width A+1) := by
  rw [width_array,Fintype.card_fin,width_table,mul_assoc]

theorem advance_cost (ls : Layers A n (c*(u+1))) (ha : width A ≤ u) :
    Cost ((ls.length+1)*n*(u+1)) (u+1) (18*c+30) (advance ls) := by
  have hp := Scan.take_cost (Table A n) (Fin.castSucc_injective ls.length)
  have hc := Computes.array (F:=fun i => (ls.get i).act) (fun i => (ls.get i).cost)
  have hs := ((Computes.copy (Table A n)).tensor (hp.seq hc)).output
    (Wiring.cons (Table A n) ls.length).symm
  apply Cost.of_comp hs
  · simp only [Fintype.card_fin,width_table]
    have hn := Nat.mul_le_mul_left n (Nat.add_le_add_right ha 1)
    have hm := Nat.mul_le_mul_left ls.length hn
    ring_nf at hn hm ⊢
    omega
  · ring_nf
    omega

end HexagonV2.Lookup
