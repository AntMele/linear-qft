import UnitaryQFT.Classical.Enumerate
import UnitaryQFT.Classical.Cost

/-! The exhaustive generator is a computability proof. At linear
length it already constructs a candidate list larger than any fixed
exponential in the number of input wires. This is a lower bound on
the explicit enumeration, not on all circuit generation algorithms. -/
namespace UnitaryQFT.Preprocessing.Search
open Filter

variable {n g s : ℕ}

theorem alphabet_size (n : ℕ) : 2*n ≤ (alphabet n).length := by
  have h (xs : List (Fin n)) : 2*xs.length ≤ (xs.flatMap row).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have : 2 ≤ (row i).length := by simp [row]
      omega
  simpa only [List.length_finRange,alphabet] using h (List.finRange n)

theorem enumeration_size (n g : ℕ) :
    (enumerate n (g+1)).length = (alphabet n).length * (enumerate n g).length + 1 := by
  let f (a : Gate n) := (enumerate n g).map (a::·)
  have he (gs : List (Gate n)) :
      (gs.flatMap f).length = gs.length * (enumerate n g).length := by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [f,List.length_map,add_comm]
  rw [enumerate,List.length_cons]
  exact congrArg Nat.succ (he _)

theorem size_lower (n g : ℕ) : (2*n)^g ≤ (enumerate n g).length := by
  induction g with
  | zero => simp [enumerate]
  | succ g ih =>
    rw [enumeration_size,pow_succ']
    exact Nat.le_succ_of_le (Nat.mul_le_mul (alphabet_size n) ih)

/-- In particular, enumerating all possible seed circuits violates
the single-exponential budget of Appendix G. -/
theorem beyond_seed (K : ℕ) (hs : 2^K < s) (hw : s ≤ n) (hg : s ≤ g) :
    2^(K*s) < (enumerate n g).length := by
  have ht : 0 < 2^K := by positivity
  rw [pow_mul]
  exact (Nat.pow_lt_pow_left (show 2^K < 2*n by omega) (by omega : s ≠ 0)).trans_le
    ((Nat.pow_le_pow_right (by omega : 0 < 2*n) hg).trans (size_lower n g))

theorem beyond_quasilinear (K d : ℕ) :
    ∀ᶠ s in atTop, ∀ n g : ℕ, s ≤ n → s ≤ g →
      K * quasi d s < (enumerate n g).length := by
  obtain ⟨A,hA⟩ := poly_exp (d+1)
  filter_upwards [eventually_gt_atTop (2^(K*A+1))] with s hs
  intro n g hn hg
  refine lt_of_le_of_lt ?_ (beyond_seed (K*A+1) hs hn hg)
  have hc : K*A ≤ 2^(K*A*s) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_right _ (by have := Nat.two_pow_pos (K*A+1); omega)))
  calc
    _ ≤ K * s^(d+1) := by
      rw [quasi,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (digits_le _) _))
    _ ≤ K*(A*2^s) := Nat.mul_le_mul_left _ (hA _)
    _ ≤ _ := by
      rw [add_mul,one_mul,pow_add,←mul_assoc]
      exact Nat.mul_le_mul_right _ hc

end UnitaryQFT.Preprocessing.Search
