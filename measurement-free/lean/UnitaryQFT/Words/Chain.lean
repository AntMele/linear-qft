import UnitaryQFT.Words.Couple

/-! Build each word from subwords, extending the Fourier transform by one subword at each step. The total width of all rows bounds the cost of each permutation. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Words

open Twirl Layer Outer Calibration
variable {A B D I : Type} {m n p a b w h s k r g j : ℕ} {d e : ℝ}

open Correction (tol)
variable {u : Layer.Settings}


def amount (s : ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => amount s n + s

theorem amount_eq (s n : ℕ) : amount s n = s * (n+1) := by
  induction n with
  | zero => simp [amount]
  | succ n ih => rw [amount,ih,Nat.mul_succ _ (n+1)]

def shorter (u : Layer.Settings) (p : ℕ) := side u.widthConstant p
def price (u : Layer.Settings) := u.scale + Wide.cost u.product + 221
def denom (u : Layer.Settings) := u.divisor + Wide.divisor u.product

def chain (f : Wide.Ready u.product p) (h : u.start ≤ p) :
    (n : ℕ) → Circuit (Rows (count p) (amount (shorter u p) n))
  | 0 => u.run p h
  | n+1 => combine (chain f h n)
      (couple f (amount (shorter u p) n) (shorter u p)).circuit (u.run p h)

theorem chain_size (f : Wide.Ready u.product p) (h : u.start ≤ p)
    (hw : amount (shorter u p) n ≤ Dyadic.wordWidth p) :
    Size (chain f h n) ((n+1)*(price u*2^p)) := by
  have ha := (u.verified h).1
  induction n with
  | zero =>
    rw [chain]
    refine ha.mono ?_
    simp only [zero_add, one_mul, price, add_mul]
    omega
  | succ n ih =>
    rw [amount] at hw
    have hc := ih ((Nat.le_add_right _ _).trans hw)
    have ht := Nat.mul_le_mul_right (count p) hw
    rw [Outer.packed f.width_ok.large] at ht
    rw [chain]
    refine (combine_size hc (couple_size f _ _) ha).mono ?_
    rw [mul_left_comm (count p) 25, mul_comm (count p)]
    have hi := Nat.mul_le_mul_left 25 ht
    rw [add_mul _ 1,one_mul]
    simp only [price, add_mul,shorter] at hi ⊢
    omega

theorem chain_ok (f : Wide.Ready u.product p) (h : u.start ≤ p)
    (hw : amount (shorter u p) n ≤ Dyadic.wordWidth p) :
    Close (chain f h n) (copies (count p) (qft (amount (shorter u p) n)))
      (((n:ℝ)+1)*(2*tol (denom u) p)) := by
  have ha := (u.verified h).2
  have ht := Correction.mono u.positive (Nat.le_add_right _ (Wide.divisor u.product)) p
  have he := Correction.mono (Wide.positive u.product) (Nat.le_add_left _ u.divisor) p
  change _ ≤ tol (denom u) p at ht he
  induction n with
  | zero =>
    rw [chain]
    exact ha.mono (by push_cast; linarith [Correction.pos (denom u) p])
  | succ n ih =>
    rw [amount] at hw
    have hc := ih ((Nat.le_add_right _ _).trans hw)
    have hv := couple_ok f (hw.trans (show Dyadic.wordWidth p ≤ Wide.width p by
      unfold Wide.width;omega))
    rw [chain]
    exact (combine_ok hc hv ha).mono (by push_cast;linarith)

end Words

end UnitaryQFT.Preprocessing.Wired
