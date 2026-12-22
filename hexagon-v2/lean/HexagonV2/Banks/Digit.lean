import HexagonV2.Banks.Position

/-!
# The constant bank of binary digits of π/4

The initial digits are copied in each local table. The global table
contains all digits, padded when its address is wider than a digit label.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def digitTable (p m D u : ℕ) : Table m D u :=
  Reg.enc.symm fun j : TablePos m D u =>
    Circle.digit ((Sum.elim (fun t => t.2.val) Fin.val j : ℕ) : Word (p+5))

theorem digit_bit (p : ℕ) (j : TablePos m D u) :
    atBit (digitTable p m D u) j =
      Circle.digit ((Sum.elim (fun t => t.2.val) Fin.val j : ℕ) : Word (p+5)) := by
  rw [atBit,digitTable,Equiv.apply_symm_apply]

theorem digit_ok (hm : m*2^D = 2^p) (hp : p+5 ≤ u)
    (x : In q g) (i : Fin m) (a : Label p) :
    yes (request .digit q D u true (i.val:Word p) a)
      ((digitTable p m D u).1 i) (digitTable p m D u).2 ↔
      reads .digit x a = true := by
  have ha := ZMod.val_lt a.2
  by_cases h : 2^D ≤ a.2.val
  · have hf : far .digit D i.val a = true := by simp [far,h]
    let j : Fin (2^u) := ⟨a.2.val,ha.trans_le (Nat.pow_le_pow_right (by decide) hp)⟩
    rw [yes_global i (row_lt hm i) hf (show there .digit a = j.val from rfl)]
    rw [digit_bit]
    simp [reads,j]
  · have hf : far .digit D i.val a = false := by simp [far,h]
    let j : Fin (2^D) := ⟨a.2.val,lt_of_not_ge h⟩
    have hh : here .digit q D i.val a = (seg 0 j).val := by
      simp [here,seg,j,Nat.mod_eq_of_lt (lt_of_not_ge h)]
    rw [yes_local i (row_lt hm i) hf hh]
    rw [digit_bit]
    simp [reads,j,seg]

end HexagonV2.Banks
