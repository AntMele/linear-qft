import UnitaryQFT.Fast.Loop

/-! The leading bit of the radicand determines the normalization
shift. We make one pass over its bits, use a fixed number of Newton
steps at this width and check the square of the next integer. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}
namespace Newton

variable {X c : ℕ} {m : Multiplier}

def finish (n : ℕ) (m : Multiplier) (X : ℕ) : Charged ℕ :=
  let k := n+8
  let w := scan (precision k)
  if X = 0 then ⟨0,w⟩ else
    let x := scaled k X
    let y := loop m k x (count k)
    let v := m x y.out
    let r := v.out >>> (2*k-exponent X)
    let t := m (r+1) (r+1)
    ⟨if t.out ≤ X then r+1 else r, y.cost+v.cost+t.cost+6*w⟩

theorem finish_correct (hm : Valid m (precision (n+8))) (h : X ≤ 2^n) :
    (finish n m X).out = Nat.sqrt X := by
  by_cases hx : X = 0
  · subst X; simp [finish]
  have hi := normalized h hx
  have hw := (limits (n+8)).1
  have hh : scaled (n+8) X ≤ 2^precision (n+8) := hi.bits.trans (by omega)
  have hy := (Accurate.bits hi (sequence_correct hi (count (n+8)))).trans hw
  have he : guess n X + 1 ≤ 2^precision (n+8) := by
    have hg := (bracket h hx).1.trans (Nat.sqrt_le_self X) |>.trans h
    rw [pow_add] at hw
    have : 0 < 2^n := by positivity
    omega
  simp only [finish,if_neg hx,loop_correct hm hi,hm _ hh _ hy]
  change (if (m (guess n X+1) (guess n X+1)).out ≤ X then guess n X+1 else guess n X) = X.sqrt
  rw [hm _ he _ he]
  exact corrected_eq h hx

theorem finish_cost (hm : Budget m c) (n X : ℕ) :
    (finish n m X).cost ≤ (count (n+8)+1)*(3*c+7*scan (precision (n+8))) := by
  unfold finish
  dsimp only
  split
  · dsimp only; rw [add_mul,one_mul]; omega
  · refine (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (loop_budget hm ..) (hm ..)) (hm ..)) _).trans ?_
    have : 0 ≤ count (n+8)*scan (precision (n+8)) := Nat.zero_le _
    nlinarith

end Newton

theorem Valid.mono {m : Multiplier} (h : Valid m k) (hle : n ≤ k) : Valid m n :=
  fun x hx y hy => h x (hx.trans (Nat.pow_le_pow_right (by decide) hle)) y
    (hy.trans (Nat.pow_le_pow_right (by decide) hle))

open Newton

def sqrt (a X : ℕ) := finish (2^a) (multiply (a+5)) X

theorem precision_le (a : ℕ) : precision (2^a+8) ≤ 2^(a+5) := by
  unfold precision
  rw [pow_add]
  have : 0 < 2^a := by positivity
  omega

theorem sqrt_correct {X : ℕ} (h : X ≤ 2^(2^a)) : (sqrt a X).out = Nat.sqrt X :=
  finish_correct ((multiply_valid _).mono (precision_le a)) h

end UnitaryQFT.Preprocessing.Fast
