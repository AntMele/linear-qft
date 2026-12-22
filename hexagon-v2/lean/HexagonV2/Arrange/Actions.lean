import HexagonV2.Arrange.Input

/-!
# Computing the two possible carry updates

Each word processor sees the high digit from one output and the low
digit from the next. It computes the outgoing carry for both choices
of its incoming carry.
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem lift_cost (q : ℕ) :
    Computes (liftBit (M:=2^q)) (10*q) 9 := by
  have hh := (pick_widen q 1).compute.input oneBit_wire.symm
  rw [width_word] at hh
  exact hh.change (fun b => by cases b <;> simp [liftBit,widen])

def bias (t : Bool) (x : Word q × Bool) :=
  result t (x.1,liftBit x.2)

theorem bias_cost :
    ∃ c, ∀ q : ℕ, ∀ t, Computes (bias (q:=q) t) (c*(q+1)) (c*(q+1)) := by
  obtain ⟨c,hc⟩ := Scan.adder
  refine ⟨c+19,?_⟩
  intro q t
  have h := ((Computes.copy (Word q)).tensor (lift_cost q)).seq (hc t q)
  have he := Nat.mul_le_mul_left c (Nat.add_le_add_right (round_length q).2 1)
  ring_nf at he
  apply h.mono
  · rw [width_word]; ring_nf; omega
  · rw [max_self]; ring_nf; omega

def functionPair (x : Bool × Bool) : Step Bool := fun b => if b then x.2 else x.1

theorem next_cost :
    ∃ c, ∀ q : ℕ, Computes (next (M:=2^q)) (c*(q+1)) (c*(q+1)) := by
  obtain ⟨c,hc⟩ := bias_cost
  obtain ⟨d,hd⟩ := Arithmetic.comparison_cost
  obtain ⟨a,ha⟩ := Local.of_fun functionPair
  refine ⟨2*(c+d+40)+a,?_⟩
  intro q
  have one (b : Bool) : Computes (fun z : Saved q => next z b)
      ((c+d+40)*(q+1)) ((c+d+40)*(q+1)) := by
    have hh := ((Computes.copy (Word q)).fork (Computes.const _ b)).seq (hc q true)
    have h := ((Pick.snd (Word q) (Word q)).compute.fork (hh.onFirst (Word q))).seq (hd q)
    have he := Nat.mul_le_mul_left d (Nat.add_le_add_right (round_length q).2 1)
    exact (h.seq (Pick.fst Bool Bool).compute).mono
      (by simp only [width_word,width_bool]; ring_nf; omega) (by ring_nf at he ⊢; omega)
  have h := ((one false).fork (one true)).seq ha
  apply (h.change ?_).mono
  · ring_nf; omega
  · ring_nf; omega
  · intro x
    funext b
    cases b <;> rfl

theorem wrap_cost :
    ∃ c, ∀ q : ℕ, Computes (fun z : Saved q => wrap z.1 z.2)
      (c*(q+1)) (c*(q+1)) := by
  obtain ⟨d,hd⟩ := Arithmetic.comparison_cost
  refine ⟨d+450,?_⟩
  intro q
  have h := ((read_cost q).fork (Pick.fst (Word q) (Word q)).compute).seq (hd q)
  have he := Nat.mul_le_mul_left d (Nat.add_le_add_right (round_length q).2 1)
  exact (h.seq (Pick.fst Bool Bool).compute).mono
    (by simp only [width_word,width_bool]; ring_nf; omega) (by ring_nf at he ⊢; omega)

end HexagonV2.Arrange
