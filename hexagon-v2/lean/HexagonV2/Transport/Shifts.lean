import HexagonV2.Transport.Join

/-!
# Fixed arithmetic on one row

Removing a low bit, reading it, and appending a bit use disjoint
one-bit selections. Their depth is independent of the word size.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open Replicate (pairs twice pairs_val)

theorem low_pick (p : ℕ) : Pick (fun x : Word p => bit x 0) := by
  let s : Unit → Option (Fin p) := fun _ => if h : 0 < p then some ⟨0,h⟩ else none
  refine Pick.of_bits s (fun i j _ _ _ => Subsingleton.elim (α:=Unit) i j) ?_
  intro x i
  by_cases h : 0 < p
  · simp only [s,dif_pos h,Option.map_some,Option.getD_some]
    rfl
  · change bit x 0 = _
    simp [s,h,bit_high x (not_lt.mp h)]

theorem pairs_pick (p : ℕ) : Pick (pairs (p:=p)) := by
  let s (i : Fin p) : Option (Fin p) :=
    if h : i.val+1 < p then some ⟨i.val+1,h⟩ else none
  refine Pick.of_bits s ?_ ?_
  · intro i j k hi hj
    unfold s at hi hj
    split at hi <;> try contradiction
    split at hj <;> try contradiction
    have he := (Option.some.inj hi).trans (Option.some.inj hj).symm
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val he))
  · intro x i
    change Fin p at i
    change bit (pairs x) i.val = _
    rw [bit,pairs_val]
    change (x.val / 2^1).testBit i.val = _
    rw [Nat.testBit_div_two_pow]
    by_cases h : i.val+1 < p
    · simp only [s,dif_pos h,Option.map_some,Option.getD_some]
      rfl
    · exact (bit_high x (not_lt.mp h)).trans (by simp [s,h])

def inc (p : ℕ) (i : Fin p) : Unit ⊕ Fin p :=
  if i.val = 0 then .inl () else .inr ⟨i.val-1,by omega⟩

theorem inc_injective (p : ℕ) : Function.Injective (inc p) := by
  intro i j h
  unfold inc at h
  split at h <;> split at h <;> simp at h <;> omega

theorem shift_pick (p : ℕ) : Pick (fun z : Bool × Word p => twice z.2 z.1) := by
  refine Pick.of_bits (fun i => some (inc p i)) ?_ ?_
  · intro i j k hi hj
    exact inc_injective _ ((Option.some.inj hi).trans (Option.some.inj hj).symm)
  · rintro ⟨b,x⟩ i
    change Fin p at i
    change bit (twice x b) i.val = atBit (b,x) (inc p i)
    rw [twice,bit_cast _ i.isLt,show 2*x.val+b.toNat = Nat.bit b x.val by cases b <;> simp [Nat.bit]]
    rcases i with ⟨_|j,h⟩
    · rw [Nat.testBit_bit_zero]
      rfl
    · rw [Nat.testBit_bit_succ]
      rfl

def raiseRank (b : Bool) (z : Bool × Word p) : Word p := twice z.2 (b && z.1)

theorem raise_cost (p : ℕ) (b : Bool) :
    Computes (raiseRank (p:=p) b) (20*(p+1)) 18 := by
  cases b
  · have hh := ((Computes.zero Bool Bool).tensor (Computes.copy (Word p))).seq
      (shift_pick p).compute
    exact hh.mono (by rw [width_bool,width_word]; omega) (by omega)
  · exact (shift_pick p).compute.mono (by rw [width_word]; omega) (by omega)

end HexagonV2.Transport
