import LinearQFT.Resource.Twirl

/-!
The phase band of Figure 3. The state is defined by the gates that are
actually retained. Its expression in terms of the omitted low bits is a
theorem. All modular arithmetic is on the integer numerator of the phase.
-/

noncomputable section
namespace LinearQFT.Resource
open Finset
open scoped Real

variable {p : ℕ}

def grid (p : ℕ) := range p ×ˢ range p

def kept (p w : ℕ) : Finset (ℕ × ℕ) :=
  (grid p).filter fun z => p-w ≤ z.1+z.2 ∧ z.1+z.2 < p

def missing (p w : ℕ) : Finset (ℕ × ℕ) :=
  (grid p).filter fun z => z.1+z.2 < p-w

def weight (x y : Word p) (z : ℕ × ℕ) : ℕ :=
  (2^z.1 * digit x.val z.1) * (2^z.2 * digit y.val z.2)

def band (w : ℕ) (x y : Word p) := ∑ z ∈ kept p w, weight x y z
def omitted (w : ℕ) (x y : Word p) := ∑ z ∈ missing p w, weight x y z

theorem kept_card (p w : ℕ) : (kept p w).card ≤ p*w := by
  have H := Finset.card_le_card_of_injOn (s := kept p w) (t := range p ×ˢ range w)
    (fun z => (z.1, p-1-(z.1+z.2))) (by
      rintro ⟨i,j⟩ h
      simp only [mem_coe, kept, grid, mem_filter, mem_product, mem_range] at *
      omega) (by
      rintro ⟨i,j⟩ hi ⟨u,v⟩ hu h
      simp only [mem_coe, kept, grid, mem_filter, mem_product, mem_range, Prod.mk.injEq] at *
      omega)
  simpa using H

theorem weight_pow (x y : Word p) (i j : ℕ) :
    weight x y (i,j) = 2^(i+j) * (digit x.val i * digit y.val j) := by
  simp only [weight, pow_add]
  ring

theorem all_weights (x y : Word p) : ∑ z ∈ grid p, weight x y z = x.val * y.val := by
  have h (z : Word p) : ∑ i ∈ range p, 2^i * digit z.val i = z.val := by
    rw [binary_prefix, Nat.mod_eq_of_lt (ZMod.val_lt z)]
  rw [grid, sum_product]
  change (∑ i ∈ range p, ∑ j ∈ range p,
    2^i * digit x.val i * (2^j * digit y.val j)) = _
  rw [← sum_mul_sum, h, h]

theorem band_add (w : ℕ) (x y : Word p) :
    (band w x y : Word p) + (omitted w x y : Word p) = x*y := by
  have he : x*y = (↑(∑ z ∈ grid p, weight x y z) : Word p) := by
    rw [all_weights, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [he, band, omitted, kept, missing, sum_filter, sum_filter, Nat.cast_sum,
    Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases h : i+j < p
  · by_cases hw : i+j < p-w
    · simp [hw, not_le.mpr hw]
    · simp [h, hw, le_of_not_gt hw]
  · have hh : ¬ i+j < p-w := by omega
    have hz : (↑(weight x y (i,j)) : Word p) = 0 := by
      rw [weight_pow, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (le_of_not_gt h)) _
    simp [h, hh, hz]

theorem omitted_swap (w : ℕ) (x y : Word p) : omitted w x y = omitted w y x := by
  unfold omitted missing grid
  rw [sum_filter, sum_filter, sum_product, sum_product, sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [weight, Nat.add_comm i j, mul_comm (2^i * digit x.val i)]

theorem omitted_zero (h : p ≤ w) (x y : Word p) : omitted w x y = 0 := by
  simp [omitted, missing, Nat.sub_eq_zero_of_le h]

theorem omitted_prefix (w : ℕ) (x y : Word p) :
    omitted w x y = ∑ i ∈ range p, 2^i * digit x.val i * (y.val % 2^(p-w-i)) := by
  rw [omitted, missing, grid, sum_filter, sum_product]
  apply sum_congr rfl
  intro i _
  have he : (range p).filter (fun j => (i,j).1 + (i,j).2 < p-w) = range (p-w-i) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he, ← binary_prefix, mul_sum]
  rfl

/-- Product state after Hadamards followed by exactly the retained gates. -/
def raw (p w : ℕ) : Ket (Pair p) := fun z =>
  invM p * χ (band w z.1 z.2 : Word p)

def delta (w : ℕ) (x y : Word p) : ℝ := 2 * π * (omitted w x y / (2:ℝ)^p)
def residual (p w : ℕ) : Ket (Pair p) := fun z => phase (-delta w z.1 z.2)

theorem raw_product (w : ℕ) (x y : Word p) :
    raw p w (x,y) = invM p * ∏ z ∈ kept p w, χ (weight x y z : Word p) := by
  simp only [raw, band, Nat.cast_sum, χ_sum]

theorem raw_factor (w : ℕ) (x y : Word p) :
    raw p w (x,y) = choi p (x,y) * residual p w (x,y) := by
  rw [choi_apply]
  have h : residual p w (x,y) = χ (-(omitted w x y : Word p)) := by
    rw [χ_neg, χ_nat, residual, phase_neg]
    rfl
  rw [h, mul_assoc, ← χ_add, ← band_add w, add_neg_cancel_right]
  rfl

theorem raw_perfect {w : ℕ} (h : p ≤ w) : raw p w = choi p := by
  funext ⟨x,y⟩
  rw [raw_factor]
  simp [residual, delta, omitted_zero h]

theorem raw_norm (p w : ℕ) : len (raw p w) = 1 := by
  rw [← choi_norm p]
  apply len_eq_of_sq
  rw [len_sq, len_sq]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp [raw_factor, residual]

end LinearQFT.Resource
