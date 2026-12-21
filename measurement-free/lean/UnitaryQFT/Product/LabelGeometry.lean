import UnitaryQFT.Product.LabelCompact

/-! The two levels of blocking. Write l for the address length and
choose B as the largest power of two at most l. First compact blocks
of B³ bits, then split each into B blocks of B² bits and compact again.
The final lookup moves only B² bits per surviving record. -/
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel

variable {s n a b c q : ℕ}

private theorem bits_fit (hb : 16 ≤ b) : 4*b+25 ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    omega

structure Shape (s n a b c : ℕ) : Prop where
  split : logSize s = a + 3*b
  room : 25 ≤ c
  lower : c ≤ a
  capacity : 32768*n ≤ 2^c
  keys : a+1 ≤ 2*2^b
  second : c+b+1 ≤ 2*2^b
  input : 2^a * 2^(3*b) ≤ 4*s
  output : 2^c * 2^(4*b) ≤ 262144*s

theorem shape (hq : q = paperWidth s) (hs : 2 ≤ s)
    (hb : 16 ≤ Nat.log 2 (logSize s)) :
    ∃ a b c, Shape s (degree s q) a b c := by
  let l := logSize s
  let b := Nat.log 2 l
  let a := l-3*b
  let c := l-4*b+16
  have hc : 2*s ≤ 2^l := Nat.le_pow_clog (by decide : 1 < 2) _
  have hu : 2^l ≤ 4*s := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds
      (show 1 ≤ s by omega)).2.1).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))
  have hl : 0 < l := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have he : 2^b ≤ l := Nat.pow_log_le_self _ hl.ne'
  have ht : l < 2*2^b := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  change 16 ≤ b at hb
  have hf := (bits_fit hb).trans he
  have ha : l = a+3*b := by unfold a;omega
  have hm : 2^c * 2^(4*b) = 2^l * 65536 := by
    rw [← pow_add,show c+4*b=l+16 by unfold c;omega,pow_add]
    rfl
  have hw : 2^(4*b) ≤ q := by
    rw [Nat.mul_comm,pow_mul,hq]
    exact (Nat.pow_le_pow_left he 4).trans (paper_width_bounds (show 1 ≤ s by omega)).2.2.1
  have hd : degree s q * 2^(4*b) ≤ 4*s :=
    (Nat.mul_le_mul_left (degree s q) hw).trans (Nat.div_mul_le_self (4*s) q)
  refine ⟨a,b,c,ha,by unfold c;omega,by unfold a c;omega,?_,by omega,
    by unfold c;omega,?_,by omega⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(4*b))
    rw [Nat.mul_assoc,hm]
    omega
  · rwa [← pow_add,← ha]

private theorem phase_cost {l W M : ℕ} (C : ℕ) (h : l+1 ≤ 2*2^b)
    (hW : W ≤ 3*b) (hu : 2^l*2^(3*b) ≤ M*s) :
    2*C*2^l*((l+1)^3+2^W) ≤ 18*C*M*s := by
  have h₁ : (l+1)^3 ≤ 8*2^(3*b) := by
    apply (Nat.pow_le_pow_left h 3).trans_eq
    rw [mul_pow,Nat.mul_comm 3,pow_mul]
    rfl
  have h₂ : 2^W ≤ 2^(3*b) := Nat.pow_le_pow_right (by decide) hW
  calc
    _ ≤ 2*C*2^l*(9*2^(3*b)) := Nat.mul_le_mul_left _ (by omega)
    _ = 18*C*(2^l*2^(3*b)) := by ring
    _ ≤ 18*C*(M*s) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

theorem Shape.cost (h : Shape s n a b c) (C : ℕ) :
    2*C*2^a*((a+1)^3+2^(3*b)) +
      2*C*2^(c+b)*((c+b+1)^3+2^(2*b)) +
      (10000*2^c*(c+1)^2*(c+1+2^(2*b)) + n*(616*2^(2*b))) ≤
      (5000000*C + 32000000000)*s := by
  have h₁ := phase_cost C h.keys le_rfl h.input
  have hh : 2^(c+b)*2^(3*b) ≤ 262144*s := by
    rw [← pow_add,show c+b+3*b=c+4*b by omega,pow_add]
    exact h.output
  have h₂ := phase_cost C h.second (show 2*b ≤ 3*b by omega) hh
  have hc : c+1 ≤ 2*2^b := by have := h.second;omega
  have hpow : 2^b ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : (c+1)^2 ≤ 4*2^(2*b) := by
    apply (Nat.pow_le_pow_left hc 2).trans_eq
    rw [mul_pow,Nat.mul_comm 2 b,pow_mul]
    rfl
  have h₃ : 10000*2^c*(c+1)^2*(c+1+2^(2*b)) ≤ 31457280000*s := calc
    _ ≤ 10000*2^c*(4*2^(2*b))*(3*2^(2*b)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (by omega)
    _ = 120000*(2^c*2^(4*b)) := by rw [show 4*b=2*b+2*b by omega,pow_add];ring
    _ ≤ 120000*(262144*s) := Nat.mul_le_mul_left _ h.output
    _ = _ := by ring
  have h₄ : n*(616*2^(2*b)) ≤ 161480704*s := calc
    _ ≤ 2^c*(616*2^(4*b)) := by
      have := h.capacity
      gcongr <;> omega
    _ = 616*(2^c*2^(4*b)) := by ring
    _ ≤ 616*(262144*s) := Nat.mul_le_mul_left _ h.output
    _ = _ := by ring
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ C*s by omega,show 0 ≤ s by omega]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
