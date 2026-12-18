import LinearQFT.Control.Addresses

/-!
The space here is the maximum length of a scalar, not the total number
of cells in memory. It is the relevant quantity for converting word
operations into bit operations on the random-access machine.
-/

namespace LinearQFT.Control
open DecodeRAM

theorem limit_bits (h p d D : ℕ) :
    bits (shape (4*h) h p d D).cap ≤ bits (capFactor d D) + (max (bits h) (bits p) + 2) := by
  have hh : (shape (4*h) h p d D).cap ≤ capFactor d D * (h+p+1) := by
    rw [cap_eq,capFactor]
    unfold limit Decoder.budget
    nlinarith [Nat.zero_le (d*D*h),Nat.zero_le (d*D*p),Nat.zero_le (d*h),
      Nat.zero_le (d*p),Nat.zero_le (D*h),Nat.zero_le (D*p)]
  refine (bits_mono hh).trans ((bits_mul _ _).trans (Nat.add_le_add_left ?_ _))
  have := bits_add h p
  have := bits_add (h+p) 1
  have : bits 1 = 1 := by simp [bits]
  omega

def capLength (s : State) (p h : Term) (d D : ℕ) :=
  bits (shape (4*min (h.eval s) s.width) (min (h.eval s) s.width) (min (p.eval s) s.width) d D).cap

theorem cap_short (p h : Term) (d D : ℕ) : Short (fun s => capLength s p h d D) := by
  apply ((Short.const (bits (capFactor d D))).add
    (((Short.scalar h).max (Short.scalar p)).add (Short.const 2))).mono
  intro s
  exact (limit_bits _ _ _ _).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (max_le_max (bits_mono (min_le_left _ _)) (bits_mono (min_le_left _ _))) _) _)

theorem Short.decoded {f : State → ℕ} (hf : Short f) (p h : Term) (d D : ℕ) :
    Short (fun s => f (s.decoded (min (p.eval s) s.width) (min (h.eval s) s.width) d D)) := by
  apply hf.row
  intro s i
  exact (packed_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (min_le_right _ _))

theorem Short.product {f : State → ℕ} (hf : Short f) (a b : Term) :
    Short (fun s => f (s.product a b)) :=
  hf.bind (((Short.scalar a).add (Short.scalar b)).mono
    (g := fun s => bits (shiftAdd (a.eval s) (b.eval s) (bits (a.eval s))))
    (fun _ => shiftAdd_bound _ _ _))

namespace Script

def peak (s : State) : Script → ℕ
  | .basic k => k.peak s
  | .seq a b => max (a.peak s) (b.peak s)
  | .test v a b => max (v.peak s) (max (a.peak s) (b.peak s))
  | .loop n b =>
    max (n.peak s) (Finset.univ.sup (fun i : Fin (n.eval s) => b.peak (s.bind i.val)))
  | .product a b k => max (a.peak s + b.peak s) (k.peak (s.product a b))
  | .sense q k => max (q.peak s) (Finset.univ.sup
      (fun z : (q.eval s).Reply => k.peak (s.push ((q.eval s).save z))))
  | .decode p h d D k => max (max (p.peak s) (h.peak s))
      (max (capLength s p h d D) (k.peak (s.decoded (min (p.eval s) s.width) (min (h.eval s) s.width) d D)))

theorem short (k : Script) : Short (fun s => k.peak s) := by
  induction k with
  | basic k => exact k.short
  | seq a b ha hb => exact ha.max hb
  | test v a b ha hb => exact v.short.max (ha.max hb)
  | loop n _ ih => exact n.short.max (ih.each n)
  | product a b _ ih => exact (a.short.add b.short).max (ih.product a b)
  | sense q _ ih => exact q.short.max (ih.replies q)
  | decode p h d D _ ih =>
    exact (p.short.max h.short).max ((cap_short p h d D).max (ih.decoded p h d D))

/-- Allow room for the packed outcome words and a double-width
accumulator, as well as additions of offsets to addresses. -/
def wordBits (k : Script) (s : State) := 4 * (s.width+1 + k.peak s)

theorem word_bound (k : Script) (a : ℕ) :
    ∃ c : ℕ, ∀ s : State, s.Fits a → k.wordBits s ≤ c*(s.width+1) := by
  obtain ⟨b,hb⟩ := k.short a
  refine ⟨4*(1+b),fun s hs => ?_⟩
  rw [wordBits,mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (hb _ hs) _)

end Script
end LinearQFT.Control
