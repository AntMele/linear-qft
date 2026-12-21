import UnitaryQFT.Wired.Reversible

/-! A NOT, CNOT or Toffoli instruction acts on a specified bit of an arbitrary register. The Toffoli expands to the same 37 elementary gates on every layout. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Listing.Control
variable {A : Type} [Reg A] [DecidableEq A] {f : A → A} {i j k : Pos A}

def flipAt (i : Pos A) : Circuit A :=
  ⟨0,fun p => Amplifier.notGate (p.data i)⟩

def toggle (i j : Pos A) (h : i ≠ j) : Circuit A :=
  ⟨0,fun p => [.CNOT (p.data i) (p.data j) (p.one.ne h)]⟩

def double (i j k : Pos A) (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) : Circuit A :=
  ⟨0,fun p => toff (p.data i) (p.data j) (p.data k)
    (p.one.ne h) (p.one.ne hi) (p.one.ne hj)⟩

omit [DecidableEq A] in
theorem flipAt_size (i : Pos A) : Size (flipAt (A:=A) i) 6 := ⟨Nat.zero_le _,fun _ => le_rfl⟩

omit [DecidableEq A] in
theorem toggle_size (h : i ≠ j) : Size (toggle (A:=A) i j h) 1 :=
  ⟨Nat.zero_le _,fun _ => le_rfl⟩

omit [DecidableEq A] in
theorem double_size (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Size (double (A:=A) i j k h hi hj) 37 := ⟨Nat.zero_le _,fun _ => le_rfl⟩

theorem single_update {c : Circuit A} (k : Pos A)
    (V : ∀ {n : ℕ}, Place A n c.aux → State n → Bool)
    (h : ∀ {n : ℕ} (p : Place A n c.aux) (x y : State n),
      run (c.emit p) x y = (1 : Sq (State n)) x (Function.update y (p.data k) (V p y)))
    (hv : ∀ {n : ℕ} (p : Place A n c.aux) (x : A → State n), Holds p x →
      ∀ a, atBit (f a) k = V p (x a))
    (hf : ∀ a l, l ≠ k → atBit (f a) l = atBit a l) :
    Has c (move f) := by
  constructor
  · intro n p x hx a b
    rw [h,←Holds.update hx _ _ _ _ (hv _ _ hx b) (hf b)]
    simp only [Matrix.one_apply,hx.injective.eq_iff,move,of_apply]
  · intro n p x y hn l hl
    rw [h] at hn
    by_cases he : x = Function.update y (p.data k) (V p y)
    · rw [he,Function.update_of_ne (hl.1 k).symm]
    · exact False.elim (hn (Matrix.one_apply_ne he))

theorem flipAt_has (i : Pos A) (hv : ∀ a, atBit (f a) i = !atBit a i)
    (hf : ∀ a l, l ≠ i → atBit (f a) l = atBit a l) :
    Has (flipAt (A:=A) i) (move f) := by
  refine single_update i (fun p y => !y (p.data i)) ?_ ?_ hf
  · intro n p x y
    simpa only [flipAt,List.append_nil] using Amplifier.notRun (p.data i) [] x y
  · intro n p x hx a
    simp only [hv,hx.read]

theorem toggle_has (h : i ≠ j) (hv : ∀ a, atBit (f a) j = (atBit a j ^^ atBit a i))
    (hf : ∀ a l, l ≠ j → atBit (f a) l = atBit a l) :
    Has (toggle (A:=A) i j h) (move f) := by
  refine single_update j (fun p y => y (p.data j) ^^ y (p.data i)) ?_ ?_ hf
  · intro n p x y
    exact Seed.cnot_step [] _ _ (p.one.ne h) x y
  · intro n p x hx a
    simp only [hv,hx.read]

theorem double_has (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (hv : ∀ a, atBit (f a) k = (atBit a k ^^ (atBit a i && atBit a j)))
    (hf : ∀ a l, l ≠ k → atBit (f a) l = atBit a l) :
    Has (double (A:=A) i j k h hi hj) (move f) := by
  refine single_update k (fun p y => y (p.data k) ^^ (y (p.data i) && y (p.data j))) ?_ ?_ hf
  · intro n p x y
    simpa only [double,List.append_nil] using
      toff_run (p.one.ne h) (p.one.ne hi) (p.one.ne hj) [] x y
  · intro n p x hx a
    simp only [hv,hx.read]

end UnitaryQFT.Preprocessing.Wired
