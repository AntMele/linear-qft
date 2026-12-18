import LinearQFT.BitCode.Affine

/-! One binary digit of a fixed affine form needs only a bounded carry. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Form
variable (L : Form)

abbrev Carry := Fin (L.a+L.b+L.c+1)

def initial : L.Carry := ⟨L.c,by omega⟩

def atCarry (k : L.Carry) (x y : ℕ) := L.a*x + L.b*y + k.val

def digitAt (k : L.Carry) (x y : Bool) : Bool := low (L.atCarry k x.toNat y.toNat)

def advance (k : L.Carry) (x y : Bool) : L.Carry :=
  ⟨L.atCarry k x.toNat y.toNat / 2,by
    have := k.isLt
    cases x <;> cases y <;> simp [atCarry] <;> omega⟩

theorem decompose (k : L.Carry) (x y : ℕ) :
    L.atCarry k x y =
      (L.digitAt k (low x) (low y)).toNat +
      2 * L.atCarry (L.advance k (low x) (low y)) (x/2) (y/2) := by
  let t := L.atCarry k (low x).toNat (low y).toNat
  have he : L.atCarry k x y = t + 2*(L.a*(x/2) + L.b*(y/2)) := by
    change L.a*x + L.b*y + k.val = _
    conv => lhs; rw [← low_div x,← low_div y]
    unfold t atCarry
    ring
  rw [he]
  change t + _ = (low t).toNat + 2*(L.a*(x/2)+L.b*(y/2)+t/2)
  have := low_div t
  omega

@[simp] theorem step_low (k : L.Carry) (x y : ℕ) :
    low (L.atCarry k x y) = L.digitAt k (low x) (low y) := by
  rw [L.decompose k x y,pair_low]

@[simp] theorem step_high (k : L.Carry) (x y : ℕ) :
    L.atCarry k x y / 2 = L.atCarry (L.advance k (low x) (low y)) (x/2) (y/2) := by
  rw [L.decompose k x y]
  have := Bool.toNat_le (L.digitAt k (low x) (low y))
  omega

end Form

end LinearQFT.BitCode
