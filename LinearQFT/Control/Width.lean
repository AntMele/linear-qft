import LinearQFT.Control.Word

/-! No unit-cost arithmetic on unbounded integers. The bit lengths of
all subexpressions are bounded by the current word bound plus a fixed
multiple of the field width. -/

namespace LinearQFT.Control

def State.Fits (s : State) (k : ℕ) := ∀ i j, bits (s.rows i j) ≤ k*(s.width+1)

variable {s : State} {k a b : ℕ}

theorem State.Fits.mono {l : ℕ} (h : s.Fits k) (hl : k ≤ l) : s.Fits l :=
  fun i j => (h i j).trans (Nat.mul_le_mul_right _ hl)

theorem State.Fits.push (h : s.Fits k) {r : ℕ → ℕ} (hr : ∀ i, bits (r i) ≤ k*(s.width+1)) :
    (s.push r).Fits k := by
  rintro (_|i) j
  · exact hr j
  · exact h i j

theorem State.Fits.bind (h : s.Fits k) (ha : bits a ≤ k*(s.width+1)) : (s.bind a).Fits k :=
  h.push (fun i => (bits_mono (by unfold unitRow; split <;> omega : unitRow a i ≤ a)).trans ha)

theorem low_bound (b w : ℕ) (h : b < 2^w) : bits b ≤ w+1 :=
  bits_le (Nat.succ_pos w) (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem power_bound (w : ℕ) : bits (2^w) ≤ w+1 :=
  bits_le (Nat.succ_pos w) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem boolean_bound (a : Bool) : bits a.toNat ≤ 1 := by cases a <;> simp [bits]

theorem unary_bound (op : Unary) (s : State) (a : ℕ) :
    bits (op.eval s a) ≤ bits a + (s.width+1) := by
  cases op with
  | half => exact (bits_mono (Nat.div_le_self _ _)).trans (Nat.le_add_right _ _)
  | pow2 => exact (power_bound _).trans (by omega)
  | complement =>
    exact (bits_mono (Nat.sub_le 1 a)).trans ((by simp [bits] : bits 1 ≤ 1).trans (by omega))

theorem binary_bound (op : Binary) (s : State) (a b : ℕ) :
    bits (op.eval s a b) ≤ max (bits a) (bits b) + (s.width+1) := by
  cases op with
  | add => exact (bits_add a b).trans (by omega)
  | sub => exact (bits_mono (Nat.sub_le a b)).trans (by omega)
  | min => exact (bits_mono (min_le_left a b)).trans (by omega)
  | low => exact (bits_mono (Nat.mod_le a _)).trans (by omega)
  | shl =>
    rw [Binary.eval,Nat.shiftLeft_eq]
    exact (bits_mul _ _).trans (Nat.add_le_add (le_max_left _ _)
      ((power_bound _).trans (by omega)))
  | test | lt | eq => exact (boolean_bound _).trans (by omega)
  | col => exact (low_bound _ _ (Nat.mod_lt _ (by positivity : 0 < 2^s.width))).trans (by omega)

theorem Term.bound (e : Term) (h : s.Fits k) :
    bits (e.eval s) ≤ (k+e.weight)*(s.width+1) := by
  induction e with
  | lit n =>
    have h1 : bits n ≤ k+(.lit n : Term).weight := by unfold bits; rw [weight]; omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  | load i j _ => exact (h i (j.eval s)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  | unary op v hv =>
    have hu := unary_bound op s (v.eval s)
    rw [eval,weight,← Nat.add_assoc, Nat.succ_mul]
    omega
  | binary op v w hv hw =>
    have hb := binary_bound op s (v.eval s) (w.eval s)
    rw [eval,weight]
    simp only [Nat.add_mul,one_mul] at hv hw ⊢
    omega
  | ite c v w _ hv hw =>
    rw [eval,weight]
    split <;> simp only [Nat.add_mul,one_mul] at hv hw ⊢ <;> omega

end LinearQFT.Control
