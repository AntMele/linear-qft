import UnitaryQFT.Aligned.Copies
import UnitaryQFT.Multiplicity.Rank
import UnitaryQFT.Multiplicity.Factors
import UnitaryQFT.Tiles.Copies

/-! Each group receives one record per full block of requests and one for the remainder. The latter is inactive when the count is a multiple of the block size. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


abbrev Fields (p : ℕ) (A : Type) := Word p × A
abbrev Tray (m p : ℕ) (A : Type) := Data m p (Fields p A)
abbrev BatchRows (m p : ℕ) (A : Type) := Multiplicity.ListOf m p × (Fin m → A)
abbrev Line (p : ℕ) (A : Type) := Bool × Word p × Fields p A

def copiesOf (d : ℕ) (x : Word p) : Word p := ↑(x.val/2^d + 1)

def groups (d : ℕ) (z : BatchRows m p A) : Tray m p A :=
  (fun _ => true,fun i => (copiesOf d (z.1 i),z.1 i,z.2 i))

def line (z : Tray m p A) (i : Fin m) : Line p A := (z.1 i,z.2 i)
def live (v : Line p A) (j : Fin (2^d)) :=
  v.1 && (decide (v.2.1.val < v.2.2.1.val/2^d) || decide (j.val < v.2.2.1.val%2^d))

theorem copies_val (hp : 2 ≤ p) (hd : 1 ≤ d) (x : Word p) :
    (copiesOf d x).val = x.val/2^d+1 := by
  apply ZMod.val_natCast_of_lt
  have ha : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hb : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hc := (Nat.mul_le_mul_right (x.val/2^d) ha).trans (Nat.mul_div_le x.val (2^d))
  have := ZMod.val_lt x
  omega

theorem grouped (hp : 2 ≤ p) (hd : 1 ≤ d) (z : BatchRows m p A) :
    total (groups d z) = (∑ i, (z.1 i).val / 2^d) + m := by
  simp [total,amount,groups,copies_val hp hd,sum_add_distrib]

theorem total_le (hp : 2 ≤ p) (hd : 1 ≤ d) {z : BatchRows m p A}
    (ht : Multiplicity.degree z.1 ≤ k*2^d) :
    total (groups d z) ≤ k+m := by
  rw [grouped hp hd]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^d)
  rw [sum_mul]
  exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (z.1 i).val (2^d))).trans ht

theorem slot_count (hp : 2 ≤ p) (hd : 1 ≤ d) (x : Word p) (a : A) (z : ℂ) :
    (∏ i ∈ range (copiesOf d x).val, ∏ j : Fin (2^d),
      if live (true,(i:Word p),x,a) j then z else 1) = z^x.val := by
  have hu : x.val/2^d < 2^p := (Nat.div_le_self _ _).trans_lt (ZMod.val_lt x)
  rw [copies_val hp hd,prod_range_succ]
  have hs : (∏ i ∈ range (x.val/2^d), ∏ j : Fin (2^d),
      if live (true,(i:Word p),x,a) j then z else 1) = (z^(2^d))^(x.val/2^d) := by
    rw [←card_range (x.val/2^d),←prod_const,card_range]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp [live,ZMod.val_natCast_of_lt (hi'.trans hu),hi']
  rw [hs,←pow_mul]
  have hl := Multiplicity.prod_prefix (fun _ => z) (Nat.mod_lt x.val (by positivity : 0 < 2^d)).le
  simp only [live,ZMod.val_natCast_of_lt hu,lt_self_iff_false,decide_false,Bool.false_or,
    Bool.true_and,decide_eq_true_eq]
  rw [hl,prod_const,card_range,←pow_add,Nat.div_add_mod]

end Aligned

end UnitaryQFT.Preprocessing.Wired
