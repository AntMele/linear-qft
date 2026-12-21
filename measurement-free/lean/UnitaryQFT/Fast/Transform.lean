import UnitaryQFT.Fast.Butterfly
import UnitaryQFT.Classical.Cost

/-! A charged radix-two transform. The input to each recursive call
is copied into an array, so all reads in a butterfly take one lookup.
We charge for the small address multiplication as well as shifts and
additions on k+1 bits. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Residue Exact

def scan (k : ℕ) :=
  64 * Fee.plus (4*k+16) + 8 * Fee.mul (digits (8*k+16))

theorem scan_bound : ∃ A : ℕ, ∀ k : ℕ, scan k ≤ A*(k+1) := by
  obtain ⟨A,hA⟩ := poly_digits 2
  refine ⟨64*32*16 + 8*68*A*16,fun k => ?_⟩
  let d := digits (8*k+16)
  have hc : Fee.mul d ≤ 68*d^2 := by
    have hh : 1 ≤ d := digits_pos (by omega)
    unfold Fee.mul Fee.plus
    nlinarith
  have he := hc.trans (Nat.mul_le_mul_left _ (hA (8*k+16) (by omega)))
  unfold scan Fee.plus
  unfold d at he
  nlinarith

def combine (k n d : ℕ) (u v : Words) (i : ℕ) :=
  plus k (u (i%2^n)) (slide k (v (i%2^n)) (d*i))

def fft (k : ℕ) : ℕ → ℕ → Words → Charged Words
  | 0,_,x => ⟨store 1 x,scan k⟩
  | n+1,d,x =>
    let u := fft k n (2*d) (store (2^n) (part x 0))
    let v := fft k n (2*d) (store (2^n) (part x 1))
    ⟨store (2^(n+1)) (combine k n d u.out v.out),
      u.cost + v.cost + 2^(n+1)*(2*scan k)⟩

theorem fft_cost (k n d : ℕ) (x : Words) :
    (fft k n d x).cost = 2^n*(2*n+1)*scan k := by
  induction n generalizing d x with
  | zero => simp [fft]
  | succ n ih => simp only [fft,ih,pow_succ]; ring

theorem fft_correct (h : 2^n*d = 2*k) {f : Words} {x : Signal k}
    (hx : Represents k (2^n) f x) :
    Represents k (2^n) (fft k n d f).out (DFT k n d x) := by
  induction n generalizing d f x with
  | zero =>
    intro i hi
    have hi' : i = 0 := by simpa using hi
    subst i
    simpa [fft,atIndex,store,DFT] using hx 0 (by simp)
  | succ n ih =>
    have sub (e : ℕ) (he : e ≤ 1) : Represents k (2^n)
        (fft k n (2*d) (store (2^n) (part f e))).out (DFT k n (2*d) (part x e)) := by
      apply ih (descend h)
      apply stored
      intro i hi
      apply hx
      rw [pow_succ']
      omega
    rw [fft]
    apply stored
    intro i hi
    have hm := Nat.mod_lt i (show 0 < 2^n by positivity)
    have ht : d*i ≤ 2*k := by
      rw [← h,mul_comm d]
      exact Nat.mul_le_mul_right _ hi.le
    rw [butterfly h]
    exact plus_correct (sub 0 (by decide) _ hm) (slide_correct (sub 1 le_rfl _ hm) ht)

end UnitaryQFT.Preprocessing.Fast
