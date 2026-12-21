import UnitaryQFT.Calibration.Mean

/-! Classical generation of the coefficients in Appendices D and E.
We sum one column per exponent. Even this cubic method fits the
linear allowance for tabulation. The charges use the same signed
arithmetic and indexed memory operations as the table update. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Exact.Run Finset

variable {s d b : ℕ} {A : Data s}

/-- Allow two extra bits for the sign and a power of two, including
the intermediate sum over all four coordinates. -/
def width (s b : ℕ) := b+2*s+4

theorem intermediate (h : Stable A d) (hd : d ≤ b) (e : Word s)
    (X Y : Finset (Word s)) (J : Finset (Fin 4)) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ j ∈ J, atom A x y j e).natAbs < 2^(width s b-1) := by
  apply lt_of_lt_of_le (signed_size (partial_bound h e X Y J))
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

/-- The index uses a word product, a shift and subtraction modulo
2^s. We charge also for comparing with e, fetching the coordinate,
updating the accumulator and advancing each of the four counters. -/
def insert (L : ℕ) (A : Data s) (x y : Word s) (j : Fin 4) (e : Word s) :
    Charged ℤ :=
  ⟨atom A x y j e, Fee.mul L + 2*Fee.read L + 10*Fee.plus L⟩

def row (L : ℕ) (A : Data s) (e : Word s) : Charged ℤ :=
  let Z := fun x y j => insert L A x y j e
  ⟨∑ x, ∑ y, ∑ j, (Z x y j).out,
    (∑ x, ∑ y, ∑ j, (Z x y j).cost) + Fee.plus L + Fee.read L⟩

def tab (b : ℕ) (A : Data s) : Charged (Poly s) :=
  let v := Vector.ofFn (n := 2^s) fun i => row (width s b) A i.val
  let atIdx (e : Word s) := v[e.val]'(e.val_lt)
  ⟨fun e => (atIdx e).out, ∑ e, (atIdx e).cost⟩

theorem tab_out (b : ℕ) (A : Data s) : (tab b A).out = collect A := by
  funext e
  simp [tab,row,insert,collect]

def price (s b : ℕ) :=
  let L := width s b
  2^s * ((2^s)^2 * (4 * (Fee.mul L + 2*Fee.read L + 10*Fee.plus L)) +
    Fee.plus L + Fee.read L)

theorem tab_cost (b : ℕ) (A : Data s) : (tab b A).cost = price s b := by
  simp [tab,row,insert,price]
  ring

theorem price_bound (s b : ℕ) : price s b ≤ (2^s)^3 * (2048 * width s b ^ 2) := by
  have hw : 1 ≤ width s b := by unfold width; omega
  have hq : 1 ≤ ((2:ℕ)^s)^2 := by exact Nat.one_le_pow _ _ (by positivity)
  have he : 4*(Fee.mul (width s b) + 2*Fee.read (width s b) + 10*Fee.plus (width s b))
      + Fee.plus (width s b) + Fee.read (width s b) ≤ 2048 * width s b ^ 2 := by
    unfold Fee.mul Fee.read Fee.plus
    nlinarith
  rw [price,pow_succ' (2^s) 2,mul_assoc (2^s) ((2^s)^2)]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_left _ he)
  rw [mul_add ((2^s)^2),mul_add ((2^s)^2)]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hq) _)
    (Nat.le_mul_of_pos_left _ hq)

theorem price_budget (C v : ℕ) :
    ∃ K : ℕ, ∀ {p b : ℕ}, 2*divisor C ≤ p+1 → b ≤ v*(p+1) →
      price (subword C p) b ≤ K*2^p := by
  obtain ⟨k,hk⟩ := table_updates C 2
  refine ⟨2048*(v+6)^2*k,fun {p b} hp hb => ?_⟩
  have hs : subword C p ≤ p+1 := (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans
    (subword_bounds hp).2.1
  have hw : width (subword C p) b ≤ (v+6)*(p+1) := by
    rw [width,add_mul]; omega
  calc
    _ ≤ _ := price_bound _ _
    _ ≤ (2^subword C p)^3 * (2048 * ((v+6)*(p+1))^2) := by gcongr
    _ = 2048*(v+6)^2 * (tableSide C p ^ 3 * (p+1)^2) := by unfold tableSide; ring
    _ ≤ _ := by rw [mul_assoc (2048*_) k]; exact Nat.mul_le_mul_left _ (hk p hp)

end UnitaryQFT.Preprocessing.Calibration
