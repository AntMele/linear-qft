import LinearQFT.Memory.Sheets

/-!
Count bits rather than treating an array of bits as an array of full
machine words. Allocating one word per label bit would lose the bound
in Appendix C.
-/

namespace LinearQFT.Compact
open DecodeRAM

def Stores (A : Type) [Fintype A] (n : ℕ) := Fintype.card A ≤ 2^n

namespace Stores

variable {A B : Type} [Fintype A] [Fintype B] {n m : ℕ}

theorem product (h : Stores A n) (h' : Stores B m) : Stores (A × B) (n+m) := by
  rw [Stores,Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul h h'

theorem array (h : Stores A n) (B : Type) [Fintype B] [DecidableEq B] :
    Stores (B → A) (Fintype.card B * n) := by
  rw [Stores,Fintype.card_fun,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem row (h : Stores A n) (m : ℕ) : Stores (Fin m → A) (m*n) := by
  simpa only [Fintype.card_fin] using h.array (Fin m)

theorem word (h : m ≤ n) : Stores (Fin (m+1)) (bits n) := by
  rw [Stores,Fintype.card_fin]
  exact Nat.lt_of_le_of_lt h (bits_fit n)

theorem bit : Stores (Fin 2) 1 := by simp [Stores]

theorem sheet (m p : ℕ) : Stores (Sheet m p) (p*m) := by
  simpa only [mul_one] using (bit.row m).row p

end Stores

variable {h d D p : ℕ}

def scratchWords (h d D : ℕ) :=
  Fintype.card Bank * (4*h*stride d D) +
  2 * (Fintype.card Bank * (2*(unitShape h d D).cap+1)) + 2*(4*h+h) + 2*h

/-- Two sets of rows allow every fill to read from a snapshot. Two
buffers and two bit columns also cover a borrow register per check.
The second component accounts for the two output labels and for the four
measurement words and two modular differences per check. -/
def space (h p d D : ℕ) :=
  scratchWords h d D * bits (unitShape h d D).cap + 14*h*p +
  128*bits (shape (4*h) h p d D).cap

abbrev Core (h d D : ℕ) :=
  Grid h d D × (Fin 2 → Rows (unitShape h d D)) ×
  (Fin 2 → Column (4*h) × (Fin h → Fin (D+1))) × (Fin 2 → Column h)

abbrev Storage (h p d D : ℕ) :=
  (Core h d D × ((Fin 2 → Sheet (4*h) p) × (Fin 6 → Sheet h p))) ×
  (Fin 128 → Fin ((shape (4*h) h p d D).cap+1))

theorem core_bits (h d D : ℕ) :
    Stores (Core h d D) (scratchWords h d D * bits (unitShape h d D).cap) := by
  let c := (unitShape h d D).cap
  have hc : D+1 ≤ c := by unfold c unitShape; rw [cap_eq,limit]; omega
  have hw := Stores.word (le_refl c)
  have ht := ((hw.row (stride d D)).row (4*h)).array Bank
  have hr := ((hw.row (2*c+1)).array Bank).row 2
  have hb := Stores.word (show 1 ≤ c by omega)
  have hu := ((hb.row (4*h)).product ((Stores.word (show D ≤ c by omega)).row h)).row 2
  have hx := ht.product (hr.product (hu.product ((hb.row h).row 2)))
  unfold scratchWords
  convert hx using 1
  unfold c
  ring

set_option synthInstance.maxSize 512 in
theorem storage_bits (h p d D : ℕ) : Stores (Storage h p d D) (space h p d D) := by
  have hy := ((Stores.sheet (4*h) p).row 2).product ((Stores.sheet h p).row 6)
  have hw := (Stores.word (le_refl (shape (4*h) h p d D).cap)).row 128
  have hx := ((core_bits h d D).product hy).product hw
  unfold space
  convert hx using 1
  ring

end LinearQFT.Compact
