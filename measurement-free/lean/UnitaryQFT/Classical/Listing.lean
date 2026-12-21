import UnitaryQFT.Classical.Cost

/-! Section V. Charge for the short gate list once. Every subsequent
use pays only for translating the wire indices and writing the gates.
The actual number of calls comes from the overlapping block circuit. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Blocks

variable {C n m b L d : ℕ}

theorem log_input (d : ℕ) :
    ∃ T : ℕ, ∀ n : ℕ, 0 < n → quasi d (digits n) ≤ T*n := by
  obtain ⟨T,hT⟩ := poly_digits (d+1)
  refine ⟨T,fun n hn => ?_⟩
  apply le_trans _ (hT n hn)
  rw [quasi, pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (digits_le _) _)

theorem one_time (C d : ℕ) :
    ∃ T : ℕ, ∀ n m b : ℕ, 0 < n → 0 < m → b ≤ 2*C*bits n m →
      quasi d (2*b) ≤ T*(n + quasi d m) := by
  obtain ⟨A,hA⟩ := log_input d
  refine ⟨stretch d (2*(4*C)) * (A+1),fun n m b hn hm hb => ?_⟩
  have hh : 2*b ≤ 4*C*(m+digits n) := by
    change b ≤ 2*C*(m+digits n) at hb
    linarith
  apply (quasi_split d hm (digits_pos hn) hh).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have := hA n hn
  rw [add_mul, one_mul, mul_add]
  omega

theorem write_bound (s : Layout b n L) (hm : 0 < m) (hb : b ≤ 2*C*bits n m)
    (hd : 1 ≤ d) :
    (n + calls L * (2*b)) * digits (n+b) ≤
      5 * stretch 1 (2*(1+2*C)) * (n*digits n + quasi d m) := by
  have hn := s.dimensions.2.1
  have hs : n+b ≤ (1+2*C)*(n+m) := by
    have hu := (bit_range hn m).2
    rw [add_comm m n] at hu
    rw [add_mul, one_mul]
    exact Nat.add_le_add (by omega) (hb.trans (Nat.mul_le_mul_left _ hu))
  have hv : n + calls L * (2*b) ≤ 5*(n+b) := by
    have := (call_bound s).2
    omega
  calc
    _ ≤ 5 * quasi 1 (n+b) := by
      rw [quasi, pow_one, ←mul_assoc 5]
      exact Nat.mul_le_mul_right _ hv
    _ ≤ 5 * (stretch 1 (2*(1+2*C)) * (quasi 1 n + quasi 1 m)) :=
      Nat.mul_le_mul_left _ (quasi_split 1 hn hm hs)
    _ ≤ _ := by
      rw [←mul_assoc]
      apply Nat.mul_le_mul_left
      simp only [quasi, pow_one]
      exact Nat.add_le_add_left (quasi_raise hd hm) _

/-- The classical construction bound in the paper. The one-time
generation bound and the cost per output instruction are hypotheses.
The constants can absorb the local gates, padding, final permutation
and a constant-factor controlled-circuit expansion. -/
theorem listing_cost (C d A B : ℕ) (hC : 5 ≤ C) (hd : 1 ≤ d) :
    ∃ T : ℕ, ∀ n m L : ℕ, 0 < m →
      let b := blockSize C n m
      ∀ _s : Layout b n L, ∀ generate write : ℕ,
        generate ≤ A * quasi d (2*b) →
        write ≤ B * ((n + calls L * (2*b)) * digits (n+b)) →
        generate + write ≤ T * (n*digits n + m*digits m^d) := by
  obtain ⟨a,ha⟩ := one_time C d
  refine ⟨A*a + B*(5*stretch 1 (2*(1+2*C))),?_⟩
  intro n m L hm b s gen out hg hw
  have hn := s.dimensions.2.1
  have hb : b ≤ 2*C*bits n m := (block_range hC hn m).2
  have hh := (ha n m b hn hm hb).trans
    (Nat.mul_le_mul_left a (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right n (digits_pos hn)) (quasi d m)))
  rw [add_mul, mul_assoc A, mul_assoc B]
  exact Nat.add_le_add (hg.trans (Nat.mul_le_mul_left _ hh))
    (hw.trans (Nat.mul_le_mul_left _ (write_bound s hm hb hd)))

/-- At inverse-polynomial error the generation term alone is O(n),
so the bit overhead comes from writing the wire indices. -/
theorem polynomial_accuracy (C d k : ℕ) :
    ∃ T : ℕ, ∀ n m b : ℕ, 0 < n → 0 < m → m ≤ k*digits n →
      b ≤ 2*C*bits n m → quasi d (2*b) ≤ T*n ∧ n+2*b ≤ T*n := by
  obtain ⟨a,ha⟩ := one_time C d
  obtain ⟨u,hu⟩ := log_input d
  refine ⟨a*(1+stretch d k*u) + (1+4*C*(k+1)),fun n m b hn hm hk hb => ?_⟩
  rw [add_mul]
  constructor
  · apply le_trans _ (Nat.le_add_right _ _)
    have h := (quasi_scale d (digits_pos hn) hk).trans
      (Nat.mul_le_mul_left _ (hu n hn))
    rw [mul_assoc, add_mul, one_mul, mul_assoc (stretch d k)]
    exact (ha n m b hn hm hb).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))
  · apply le_trans _ (Nat.le_add_left _ _)
    have h : bits n m ≤ (k+1)*n := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_left _ (digits_le n))) (digits_le n)
    have h' := hb.trans (Nat.mul_le_mul_left _ h)
    linarith

/-- For inverse-polynomial error the same generation budget gives one
bound for bit operations and another for word operations. The two
writing costs are supplied separately, specifying the model of computation. -/
theorem polynomial_listing (C d A B k : ℕ) (hC : 5 ≤ C) :
    ∃ T : ℕ, ∀ n m L : ℕ, 0 < m → m ≤ k*digits n →
      let b := blockSize C n m
      ∀ _s : Layout b n L, ∀ generate outBits outWords : ℕ,
        generate ≤ A * quasi d (2*b) →
        outBits ≤ B * ((n + calls L * (2*b)) * digits (n+b)) →
        outWords ≤ B * (n + calls L * (2*b)) →
        generate + outBits ≤ T * (n*digits n) ∧ generate + outWords ≤ T*n := by
  obtain ⟨a,ha⟩ := polynomial_accuracy C d k
  let t := A*a + B*(5*a)
  refine ⟨t*(a+1),?_⟩
  intro n m L hm hk b s g u v hg hu hv
  have hn := s.dimensions.2.1
  obtain ⟨h₁,h₂⟩ := ha n m b hn hm hk (block_range hC hn m).2
  have hw : n + calls L * (2*b) ≤ 5*a*n := by
    have := (call_bound s).2
    rw [mul_assoc]
    omega
  have hx : A*quasi d (2*b) + B*(n+calls L*(2*b)) ≤ t*n := by
    unfold t
    rw [add_mul, mul_assoc A, mul_assoc B]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ hw)
  constructor
  · have hs : digits (n+b) ≤ (a+1)*digits n := digits_scale hn (by omega)
    have ht : 1 ≤ (a+1)*digits n := Nat.mul_pos (Nat.succ_pos a) (digits_pos hn)
    calc
      _ ≤ (A*quasi d (2*b) + B*(n+calls L*(2*b))) * ((a+1)*digits n) := by
        rw [add_mul,mul_assoc B]
        exact Nat.add_le_add (hg.trans (Nat.le_mul_of_pos_right _ ht))
          (hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)))
      _ ≤ (t*n) * ((a+1)*digits n) := Nat.mul_le_mul_right _ hx
      _ = _ := by ring
  · exact (Nat.add_le_add hg hv).trans (hx.trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos a))))

theorem exponential_listing (C d A B : ℕ) (hC : 5 ≤ C) (hd : 1 ≤ d) :
    ∃ T : ℕ, ∀ n L : ℕ, 0 < n →
      let b := blockSize C n n
      ∀ _s : Layout b n L, ∀ generate write : ℕ,
        generate ≤ A * quasi d (2*b) →
        write ≤ B * ((n + calls L * (2*b)) * digits (n+b)) →
        generate + write ≤ T * quasi d n := by
  obtain ⟨a,ha⟩ := listing_cost C d A B hC hd
  refine ⟨a*2,fun n L hn s g w hg hw => ?_⟩
  refine (ha n n L hn s g w hg hw).trans ?_
  rw [mul_assoc, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (quasi_raise hd hn) _)

end UnitaryQFT.Preprocessing
