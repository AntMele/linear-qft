import UnitaryQFT.Fast.Residue

/-! The transform length N is a power of two, and N*d=2*k.
We prove cancellation by pairing the two halves of the sum. This
works even when 2^k+1 is composite. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Residue

def root (k d : ℕ) := (2:R k)^d

theorem full (h : 2^n*d = 2*k) : root k d ^ (2^n) = 1 := by
  rw [root,←pow_mul,mul_comm d,h,period]

theorem half (h : 2^(n+1)*d = 2*k) : root k d ^ (2^n) = -1 := by
  rw [pow_succ',mul_assoc] at h
  rw [root,←pow_mul,mul_comm d,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h,radix]

theorem descend (h : 2^(n+1)*d = 2*k) : 2^n*(2*d) = 2*k := by
  rw [←mul_assoc,←pow_succ,h]

theorem congruent {S : Type} [Monoid S] {z : S} {m i : ℕ} (h : z^m = 1) :
    z^(i%m) = z^i := by
  conv => rhs; rw [←Nat.mod_add_div i m,pow_add,pow_mul,h,one_pow,mul_one]

theorem orthogonal (h : 2^n*d = 2*k) (e : ℕ) :
    ∑ i ∈ range (2^n), (root k d ^ e)^i =
      if 2^n ∣ e then ((2^n:ℕ):R k) else 0 := by
  induction n generalizing d e with
  | zero => simp
  | succ n ih =>
    have h₀ := half h
    have hc (z : R k) : ∑ i ∈ range (2^(n+1)), z^i =
        (1+z^(2^n)) * ∑ i ∈ range (2^n), z^i := by
      rw [pow_succ',two_mul,sum_range_add,add_mul,one_mul,mul_sum]
      simp only [pow_add]
    rw [hc,←pow_mul,mul_comm e,pow_mul,h₀]
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' e
    · have he : root k d ^ (2*j) = root k (2*d)^j := by
        rw [root,root,pow_mul,←pow_mul _ d 2,mul_comm d]
      have hd : (2^(n+1) ∣ 2*j) ↔ 2^n ∣ j := by
        rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide)]
      rw [he,ih (descend h),pow_mul,neg_one_sq,one_pow]
      simp only [hd]
      split <;> simp [pow_succ',two_mul,add_mul]
    · have hd : ¬ 2^(n+1) ∣ (2*j+1) := by
        intro hh
        obtain ⟨i,hi⟩ := hh
        rw [pow_succ',mul_assoc] at hi
        omega
      rw [if_neg hd,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,add_neg_cancel,zero_mul]

end UnitaryQFT.Preprocessing.Fast
