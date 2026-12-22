import UnitaryQFT.Drawing.Fixed

/-! Choosing the distances between successive selected rows. Only the initial distance and the distances drawn at selected rows matter. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gaps

open BitPlans BitPlans.Code Compact Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Source (m w : ℕ) := Word w × (Fin m → Word w)
abbrev Result (m w : ℕ) := Word w × Marks m

def next (c z : Word w) : Word w := if c = 0 then z else c - 1

def out : {m : ℕ} → Word w → (Fin m → Word w) → Result m w
  | 0, c, _ => (c, Fin.elim0)
  | _+1, c, z =>
    let t := out (next c (z 0)) (Fin.tail z)
    (t.1, Fin.cons (decide (c = 0)) t.2)

def run (z : Source m w) := out z.1 z.2

def first : {m : ℕ} → Marks m → ℕ
  | 0, _ => 0
  | _+1, x => if x 0 then 0 else first (Fin.tail x) + 1

def pop (x : Marks m) := ∑ i, if x i then 1 else 0

def place (v : Bool) (x : Marks m) : Marks (m+1) :=
  Fin.cons (α:=fun _ => Bool) v x

theorem first_le (x : Marks m) : first x ≤ m := by
  induction m with
  | zero => simp [first]
  | succ m ih =>
    rw [first]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

@[simp] theorem tail_place (v : Bool) (x : Marks m) : Fin.tail (place v x) = x := by
  funext i
  simp [Fin.tail,place]

@[simp] theorem first_place (v : Bool) (x : Marks m) :
    first (place v x) = if v then 0 else first x + 1 := by
  rw [first,tail_place]
  simp [place]

@[simp] theorem pop_place (v : Bool) (x : Marks m) :
    pop (place v x) = (if v then 1 else 0) + pop x := by
  simp only [pop, Fin.sum_univ_succ,place,Fin.cons_zero,Fin.cons_succ]

theorem masks (f : Marks (m+1) → ℂ) :
    ∑ x, f x = ∑ x : Marks m, f (place false x) + ∑ x : Marks m, f (place true x) := by
  rw [←(Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp f,Fintype.sum_prod_type,
    Fintype.sum_bool,add_comm]
  rfl

theorem predecessor (c : Word w) (hc : c ≠ 0) : (c-1).val + 1 = c.val := by
  have ha := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero c).mp hc)
  have hc' : c - 1 = ((c.val - 1:ℕ) : Word w) := by
    rw [Nat.cast_sub ha,Nat.cast_one,ZMod.natCast_zmod_val]
  rw [hc',ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt c))]
  omega

end Gaps

end UnitaryQFT.Preprocessing.Wired
