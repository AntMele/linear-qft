import UnitaryQFT.Encoding.Shear
import UnitaryQFT.Phases.Construction

/-! Composition rules for word computations. An intermediate vector may be
negated, added, or passed to either orientation of an encoder. The result
can be copied into an arbitrary target by XOR. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

abbrev V (I : Type) (s : ℕ) := I → Word s

variable {X Y : Type} [Reg X] [Reg Y] {s a b : ℕ}

theorem copy_compute [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (h : Computes f a) :
    Gates 3 (move (useOn fun x y => xorSubset univ y (f x))) (width Y + a) (width Y + a) := by
  apply Reversible.gate
  apply h X id (Projection.self X) Y (fun _ q y => xorSubset univ y q) (width Y)
  intro D _ _ _ _ q _ hq
  have hc := copy_subset (P := 3) hq univ
  rw [card_univ] at hc
  exact hc.mono le_rfl (Nat.zero_le _)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem neg_arrays (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    Computes (fun x : V I s => -x) ((Fintype.card I+1) * addBudget s) := by
  intro M _ _ _ p hp T _ _ _ F k h
  have hc := projected_targets univ hp
  rw [card_univ] at hc
  have ha : Reversible 3 (shear p) (Fintype.card I * (45*s+1)) (s+1) := by
    apply hc.change
    rintro ⟨x,y⟩
    simp [shear,useOn]
    rfl
  have hb : Reversible 3 (unshear p) (Fintype.card I * (45*s+1)) (s+1) := by
    apply ha.inverse
    intro z
    simp [shear,unshear,useOn]
  have hmid := h (M × V I s) Prod.fst Prod.snd Projection.fst Projection.snd
  have hfull := ((((hb.left T).seq hmid).seq (ha.left T)).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := useOn (fun x => F x (-p x))) hfull ?_).mono ?_ ?_
  · rintro ⟨x,t⟩
    change ((x,F x (zeros (V I s) - p x) t), zeros (V I s) - p x + p x) = _
    have hz : zeros (V I s) = 0 := by simp [V]; rfl
    simp [hz,useOn]
  · simp only [width_array,width_word,addBudget,Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
    nlinarith
  · simp only [width_array,width_word,addBudget,Nat.add_mul,Nat.mul_add]
    nlinarith [max_le_add_of_nonneg (by omega : 0 ≤ s+1) (by omega : 0 ≤ k),
      max_le_add_of_nonneg (by omega : 0 ≤ max (s+1) k) (by omega : 0 ≤ s+1)]

/-- A word computation whose cost is measured in units of addBudget. -/
def Eval (s : ℕ) (f : X → Y) (c : ℕ) := Computes f (c * addBudget s)

namespace Eval

theorem proj {f : X → Y} (h : Projection f) : Eval s f 0 := by
  rw [Eval, zero_mul]
  exact Computes.proj h

theorem map {Z : Type} [Reg Z] {f : X → Y} {g : Y → Z} (h : Eval s f a) (hg : Projection g) :
    Eval s (fun x => g (f x)) a := Computes.map h hg

theorem pair {Z : Type} [Reg Z] {f : X → Y} {g : X → Z}
    (h : Eval s f a) (hg : Eval s g b) :
    Eval s (fun x => (f x, g x)) (a+b) := by
  rw [Eval, Nat.add_mul]
  exact Computes.pair h hg

theorem add {f g : X → V I s} (h : Eval s f a) (hg : Eval s g b) :
    Eval s (fun x => f x + g x) (a+b+Fintype.card I) := by
  rw [Eval, Nat.add_mul]
  exact Computes.seq (h.pair hg) (add_arrays I s)

theorem neg {f : X → V I s} (h : Eval s f a) :
    Eval s (fun x => -f x) (a+(Fintype.card I+1)) := by
  rw [Eval, Nat.add_mul]
  exact Computes.seq h (neg_arrays I s)

theorem apply {f : X → V I s} {A : Matrix J I ℤ} (h : Eval s f a) (hA : Network A b) :
    Eval s (fun x => applyWords A (f x)) (a+b) := by
  rw [Eval, Nat.add_mul]
  exact Computes.seq h (network hA s)

end Eval

/-- Reduce integer representatives coordinate by coordinate. -/
def reduce (s : ℕ) (x : I → ℤ) : V I s := fun i => x i

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem apply_reduce (s : ℕ) (A : Matrix J I ℤ) (x : I → ℤ) :
    reduce s (A *ᵥ x) = applyWords A (reduce s x) := by
  funext j
  simp [reduce,applyWords,mulVec,dotProduct]

omit [DecidableEq I] [Fintype I] in
theorem reduce_reps (x : V I s) : reduce s (reps x) = x := by
  funext i
  simp [reduce,reps]

omit [DecidableEq I] [Fintype I] in
theorem reduce_add (s : ℕ) (x y : I → ℤ) :
    reduce s (x+y) = reduce s x + reduce s y := by
  funext i
  simp [reduce]

omit [DecidableEq I] [Fintype I] in
theorem reduce_neg (s : ℕ) (x : I → ℤ) :
    reduce s (-x) = -reduce s x := by
  funext i
  simp [reduce]

end UnitaryQFT.Encoding
