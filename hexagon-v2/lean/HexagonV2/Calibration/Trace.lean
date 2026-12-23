import HexagonV2.Calibration.Dyadic

/-!
# Arithmetic traces

Each primitive returns its value and records its operands. The arithmetic
count is the length of the resulting instruction trace, with a call to the
numbered gate simulator additionally charged its verified branch traversal
cost. Widths are checked on actual operands. These are arithmetic counts and
operand bounds, without a claim about a particular implementation of Lean
rationals or the runtime of the Lean evaluator.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing

inductive Instruction where
  | read (x : ℚ)
  | add (x y : ℚ)
  | neg (x : ℚ)
  | mul (x y : ℚ)
  | nonneg (x : ℚ)
  | path (n : ℕ) (gs : List (Gate n)) (x y : Fin n → Bool)

namespace Instruction

def Output : Instruction → Type
  | .nonneg _ => Bool
  | .path .. => Exact.Coeff
  | _ => ℚ

def execute : (op : Instruction) → op.Output
  | .read x => x
  | .add x y => x+y
  | .neg x => -x
  | .mul x y => x*y
  | .nonneg x => decide (0 ≤ x)
  | .path _ gs x y => Seed.eval gs x y

def charge : Instruction → ℕ
  | .path _ gs _ _ => Seed.work gs + 1
  | _ => 1

def bounded (b : ℕ) : Instruction → Prop
  | .read x | .neg x | .nonneg x => ∃ d, Binary x d b
  | .add x y | .mul x y => (∃ d, Binary x d b) ∧ (∃ e, Binary y e b)
  | .path n gs _ _ => n ≤ b ∧ 4*gs.length ≤ b

theorem bounded.mono {b c : ℕ} {op : Instruction} (h : bounded b op) (hbc : b ≤ c) :
    bounded c op := by
  have hh (x : ℚ) : (∃ d, Binary x d b) → ∃ d, Binary x d c :=
    fun ⟨d,hx⟩ => ⟨d,hx.mono hbc⟩
  cases op <;> simp only [bounded] at * <;>
    first | exact hh _ h | exact ⟨hh _ h.1,hh _ h.2⟩ | exact ⟨h.1.trans hbc,h.2.trans hbc⟩

def result (b : ℕ) (op : Instruction) : Prop :=
  match op with
  | .read x => ∃ d, Binary x d b
  | .neg x => ∃ d, Binary (-x) d b
  | .add x y => ∃ d, Binary (x+y) d b
  | .mul x y => ∃ d, Binary (x*y) d b
  | .nonneg _ => True
  | .path _ gs x y => (Seed.eval gs x y).Small b

theorem bounded.result {b : ℕ} {op : Instruction} (h : bounded b op) :
    result (2*b+1) op := by
  cases op with
  | read x => obtain ⟨d,hx⟩ := h; exact ⟨d,hx.mono (by omega)⟩
  | neg x => obtain ⟨d,hx⟩ := h; exact ⟨d,hx.neg.mono (by omega)⟩
  | add x y =>
    obtain ⟨⟨d,hx⟩,⟨e,hy⟩⟩ := h
    have hu := (hx.promote e).mono (by have := hy.1; omega : b+e ≤ 2*b)
    have hv := (hy.promote d).mono (by have := hx.1; omega : b+d ≤ 2*b)
    rw [add_comm e] at hv
    exact ⟨_,hu.add hv⟩
  | mul x y =>
    obtain ⟨⟨d,hx⟩,⟨e,hy⟩⟩ := h
    exact ⟨_,(hx.mul hy).mono (by omega)⟩
  | nonneg _ => trivial
  | path n gs x y =>
    exact (Seed.small gs x y).mono (h.2.trans (by omega))

theorem positive (op : Instruction) : 1 ≤ op.charge := by
  cases op <;> simp [charge]

end Instruction

structure Trace (α : Type) where
  out : α
  ops : List Instruction

namespace Trace

variable {α β : Type} {x : Trace α} {y : Trace β} {b c d e : ℕ}

def issue (op : Instruction) : Trace op.Output := ⟨op.execute,[op]⟩

def pure (x : α) : Trace α := ⟨x,[]⟩

def seq (x : Trace α) (y : Trace β) : Trace β := ⟨y.out,x.ops ++ y.ops⟩

def pair (x : Trace α) (y : Trace β) : Trace (α × β) := ⟨(x.out,y.out),x.ops ++ y.ops⟩

def map (f : α → β) (x : Trace α) : Trace β := ⟨f x.out,x.ops⟩

@[simp] theorem out_seq (x : Trace α) (y : Trace β) : (x.seq y).out = y.out := rfl
@[simp] theorem out_pair (x : Trace α) (y : Trace β) :
    (x.pair y).out = (x.out,y.out) := rfl
@[simp] theorem out_map (f : α → β) (x : Trace α) : (x.map f).out = f x.out := rfl

def count (x : Trace α) := (x.ops.map Instruction.charge).sum

structure Safe (x : Trace α) (b c : ℕ) : Prop where
  cost : x.count ≤ c
  inputs : ∀ op ∈ x.ops, Instruction.bounded b op

theorem Safe.results (h : x.Safe b c) : ∀ op ∈ x.ops, Instruction.result (2*b+1) op :=
  fun op ho => (h.inputs op ho).result

theorem Safe.length (h : x.Safe b c) : x.ops.length ≤ c := by
  apply le_trans _ h.cost
  unfold count
  clear h
  induction x.ops with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := a.positive
    omega

theorem issue_safe {op : Instruction} (h : Instruction.bounded b op) :
    (issue op).Safe b op.charge :=
  ⟨by simp [count,issue],by simpa [issue] using h⟩

theorem pure_safe (u : α) : (pure u).Safe b 0 :=
  ⟨by simp [count,pure],by simp [pure]⟩

theorem Safe.mono (h : x.Safe b c) (hb : b ≤ d) (hc : c ≤ e) : x.Safe d e :=
  ⟨h.cost.trans hc,fun op ho => (h.inputs op ho).mono hb⟩

theorem Safe.seq (hx : x.Safe b c) (hy : y.Safe b d) : (x.seq y).Safe b (c+d) := by
  refine ⟨?_,?_⟩
  · simpa [count,Trace.seq] using Nat.add_le_add hx.cost hy.cost
  · intro op h
    exact (List.mem_append.mp h).elim (hx.inputs op) (hy.inputs op)

theorem Safe.pair (hx : x.Safe b c) (hy : y.Safe b d) : (x.pair y).Safe b (c+d) :=
  ⟨(hx.seq hy).cost,(hx.seq hy).inputs⟩

theorem Safe.map (hx : x.Safe b c) (f : α → β) : (x.map f).Safe b c :=
  ⟨hx.cost,hx.inputs⟩

end Trace

end HexagonV2.Calibration
