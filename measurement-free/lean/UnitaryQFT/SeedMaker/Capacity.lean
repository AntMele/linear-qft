import UnitaryQFT.SeedMaker.Schedule

/-! The same subdivision has enough address slots for all three arrays. It also bounds the classical descriptions of the two short lists. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}


def Lookup (C : ℕ) := ∀ {s : ℕ}, 2 ≤ s →
  Computes (readAt (s:=s) (q:=paperWidth s)) (C*s)

theorem lookup_exists : ∃ C : ℕ, Lookup C := by
  obtain ⟨C,h⟩ := readAt_linear
  exact ⟨C,fun {_} hs => h rfl hs⟩

namespace Width

variable (q : Width z w h n t m)
include q

theorem positive : 2 ≤ h ∧ 2 ≤ m ∧ 1 ≤ w := by
  have hh := q.split.long
  have ht := q.split.degrees
  have hp := q.split.positive
  exact ⟨by omega,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by norm_num;omega),
    hp.2.1⟩

theorem light : 2^m*(t+8)^3 ≤ h :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t+8) (by decide))).trans q.sparse

theorem capacity (hh : h ≤ s) (hu : s ≤ 128*w) : 2^m ≤ degree s (paperWidth s) := by
  have hb : logSize s ≤ t+8 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add,q.split.bits]
    omega
  have he := (paper_width_bounds (s:=s) (by have := q.positive;omega)).2.2.2.1
  apply (Nat.le_div_iff_mul_le (by unfold paperWidth; positivity : 0 < paperWidth s)).mpr
  calc
    _ ≤ 2^m*(2*(t+8)^4) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))
    _ = 2*(2^m*(t+8)^4) := by ring
    _ ≤ _ := by have := q.sparse;omega

theorem room (hc : Lookup C) : Small.Room h m C := by
  have hl := (Nat.le_mul_of_pos_left h q.split.positive.2.2).trans_eq q.split.total
  exact ⟨q.power,q.positive.1,hc,q.capacity le_rfl (by omega),q.capacity (by omega) (by omega)⟩

theorem few_bits : (t+2)*h ≤ w := (Nat.mul_le_mul_right h q.many).trans_eq q.split.total

theorem dyadic : ∃ a : ℕ, 2*h = 2^a := by
  obtain ⟨a,ha⟩ := q.power
  exact ⟨a+1,by rw [pow_succ',ha]⟩

theorem precision : z.precision n (2*h) ≤ 4*w := by
  apply (Setup.precision_bounds ..).2.trans
  rw [←q.split.total]
  nlinarith [q.split.positive.2.2]

theorem size : h ≤ w := (Nat.le_mul_of_pos_left h q.split.positive.2.2).trans_eq q.split.total

end Width

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
