import UnitaryQFT.Product.RemainderPad

/-! The exact data in the small diagonal phase lemma of Appendix K.
Each record has a sign, an exponent and two in-range addresses.
Both an invalid label and a read into the zero padding give a zero
record, so there is no need to read a non-existent physical wire. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Filter Finset LinearQFT

variable {s p q : ℕ}

structure Entry where
  polarity : ℤ
  power : ℕ
  left : ℕ
  right : ℕ

def blank : Entry := ⟨0,0,0,0⟩

def row (i : Label s p q) : Entry :=
  let x := i.2.2.1.val + q*i.1.1.val
  let y := i.2.2.2.val + q*i.1.2.val
  if x < s ∧ y < s then
    ⟨sign s p (offset i) i.2.1.val, exponent i, x, y⟩
  else blank

def entry (p q : ℕ) (z : Padded s) : Entry := (unpack p q z).elim blank row

def Entry.term (e : Entry) (w : Shift s) : ℝ :=
  (e.polarity : ℝ) / 2^e.power *
    (if bit w.1 e.left then 1 else 0) * (if bit w.2 e.right then 1 else 0)

def Entry.valid (s p : ℕ) (e : Entry) :=
  e.left < s ∧ e.right < s ∧ e.power ≤ 4*s ∧
  (e.polarity = 0 ∨ ((e.polarity = 1 ∨ e.polarity = -1) ∧ 3*p ≤ 4*e.power))

theorem entry_valid (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s) (z : Padded s) :
    (entry p q z).valid s p := by
  have hb : blank.valid s p := by simp [Entry.valid,blank,show 0 < s by omega]
  rw [entry]
  cases unpack p q z with
  | none => exact hb
  | some i =>
    change (row i).valid s p
    unfold row
    dsimp only
    split
    next h =>
      refine ⟨h.1,h.2,exponent_bound (by omega) hs i,?_⟩
      by_cases h0 : sign s p (offset i) i.2.1.val = 0
      · exact Or.inl h0
      · refine Or.inr ⟨(signs _ _ _ _).resolve_left h0,exponent_floor hp i ?_⟩
        exact div_ne_zero (Int.cast_ne_zero.mpr h0) (by positivity)
    next => exact hb

theorem entry_term (w : Shift s) (i : Label s p q) :
    (row i).term w = coeff i * (if readX i w.1 then 1 else 0) *
      (if readY i w.2 then 1 else 0) := by
  unfold row
  dsimp only
  split
  next => rfl
  next h =>
    by_cases hx : i.2.2.1.val + q*i.1.1.val < s
    · have hy := le_of_not_gt (fun hy => h ⟨hx,hy⟩)
      simp [Entry.term,blank,readY,bit_high _ hy]
    · simp [Entry.term,blank,readX,bit_high _ (le_of_not_gt hx)]

theorem listed (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s) (w : Shift s) :
    (∑ z : Padded s, (entry p q z).term w) = approx p q w := by
  rw [approx, ←padded_sum hp hq hs]
  refine sum_congr rfl fun z _ => ?_
  rw [entry]
  cases unpack p q z with
  | none => simp [Entry.term, blank]
  | some i => exact entry_term w i

/-- The approximation is uniform over all pairs of input words. -/
theorem listed_accurate {M : ℕ} [NeZero M] (hM : M+1 = 2^p) (hp : p = 8*q)
    (hq : 0 < q) (hl : s ≤ 2^q) (hs : p ≤ s) (w : Shift s) :
    ‖turn (∑ z : Padded s, (entry p q z).term w) - turn (correction s p M q w)‖ ≤
      1/(2:ℝ)^s := by
  rw [listed hp hq hs]
  exact accurate hM hp hq hl hs w

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
