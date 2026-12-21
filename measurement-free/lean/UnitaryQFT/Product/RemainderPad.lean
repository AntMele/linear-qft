import UnitaryQFT.Product.RemainderSizes

/-! A fixed layout of five equal registers for the small correction.
Every label has a unique address. Rejected addresses contribute zero.
This pads the list to a power of two without choosing a permutation. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Filter Finset LinearQFT

variable {s p q : ℕ}

def unpack (p q : ℕ) (z : Padded s) : Option (Label s p q) :=
  if h : z.1.1.val < blocks s q ∧ z.1.2.val < blocks s q ∧
      z.2.1.val < steps s p+1 ∧ z.2.2.1.val < q ∧ z.2.2.2.val < q then
    some ((⟨_,h.1⟩, ⟨_,h.2.1⟩), ⟨_,h.2.2.1⟩, ⟨_,h.2.2.2.1⟩, ⟨_,h.2.2.2.2⟩)
  else none

def pack (i : Label s p q) : Padded s :=
  ((i.1.1.val,i.1.2.val),i.2.1.val,i.2.2.1.val,i.2.2.2.val)

theorem pack_unpack {z : Padded s} {i : Label s p q} (h : unpack p q z = some i) :
    pack i = z := by
  unfold unpack at h
  split at h
  next =>
    cases h
    simp [pack]
  next => contradiction

theorem unpack_pack (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s) (i : Label s p q) :
    unpack p q (pack i) = some i := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hb := blocks_le s hq
  have ht : steps s p + 1 ≤ 2*s := by
    have := (steps_bound s (by omega : 0 < p)).2
    have := Nat.mul_le_mul_right (steps s p) (by omega : 8 ≤ p)
    omega
  have he {n : ℕ} (a : Fin n) (ha : n ≤ 2^logSize s) :
      ((a.val : Word (logSize s))).val = a.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a.isLt.trans_le ha)]
  simp [pack, unpack, he i.1.1 (by omega), he i.1.2 (by omega), he i.2.1 (by omega),
    he i.2.2.1 (by omega), he i.2.2.2 (by omega)]

theorem padded_sum (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s)
    {A : Type} [AddCommMonoid A] (f : Label s p q → A) :
    ∑ z : Padded s, (unpack p q z).elim 0 f = ∑ i, f i := by
  calc
    _ = ∑ z : Padded s, ∑ i : Label s p q, if unpack p q z = some i then f i else 0 := by
      refine sum_congr rfl fun z _ => ?_
      cases h : unpack p q z <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (pack i), if_pos (unpack_pack hp hq hs i)]
      · intro z _ h
        exact if_neg fun he => h (pack_unpack he).symm
      · simp

theorem exponent_floor (hp : p = 8*q) (i : Label s p q) (h : coeff i ≠ 0) :
    3*p ≤ 4*exponent i := by
  have hn : sign s p (offset i) i.2.1.val ≠ 0 := by
    intro he
    simp [coeff, he] at h
  have := shift_min hn
  unfold exponent
  omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
