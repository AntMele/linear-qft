import UnitaryQFT.Lottery.Batch

/-! The intervening choice bits give precisely the weights counted by rolls, regardless of the ordering of the physical registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Rank (y : Form m k) := Σ i : Fin m, Σ j : Fin 3, Fin (size (tickets (y i) j))

def curry (y : Form m k) (D : Type) : (Rank y → D) ≃ MatrixOf y D where
  toFun f i j l := f ⟨i,j,l⟩
  invFun u r := u r.1 r.2.1 r.2.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {y : Form m k}

def picksOf (z : MatrixOf y (Choice p)) : Stream y p := fun i j l => select (z i j l)

theorem sample_avg (f : Stream y p → ℂ) :
    avg (fun z : MatrixOf y (Choice p) => f (picksOf z)) =
      ∑ u, f u / 2^rolls (restore u) := by
  let e := curry y (Choice p)
  let t := curry y (Pick p)
  rw [←avg_equiv e (fun x => f (picksOf (e x))) _ (fun _ => rfl),←t.sum_comp]
  refine (select_avg (I:=Rank y) (fun v => f (t v))).trans ?_
  refine sum_congr rfl fun u _ => ?_
  rw [rolled,Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,t,curry,Equiv.coe_fn_mk]

abbrev Full (p s t : ℕ) := Choice p × Grid s t

def separate (y : Form m k) (A B : Type) :
    MatrixOf y (A × B) ≃ MatrixOf y A × MatrixOf y B where
  toFun z := (fun i j l => (z i j l).1,fun i j l => (z i j l).2)
  invFun z i j l := (z.1 i j l,z.2 i j l)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_avg (f : Stream y p → MatrixOf y (Grid s t) → ℂ) :
    avg (fun z : MatrixOf y (Full p s t) =>
      f (picksOf (fun i j l => (z i j l).1)) (fun i j l => (z i j l).2)) =
      ∑ u, avg (f u) / 2^rolls (restore u) := by
  refine (avg_equiv (separate y (Choice p) (Grid s t)) _ (fun z => f (picksOf z.1) z.2)
    (fun _ => rfl)).trans ?_
  rw [avg_pairs]
  exact sample_avg (fun u => avg (f u))

theorem trial_avg (hm : m < 2^w) (f : ListOf m p k → ℂ) :
    avg (fun z : Source m k w => if valid z then
      avg (fun t : MatrixOf (label z) (Choice p) => f (restore (picksOf t))) else 0) =
      ∑ u, f u / 2^(rolls u + fee w (describe u)) := by
  rw [label_avg hm (fun y => avg (fun t : MatrixOf y (Choice p) => f (restore (picksOf t)))),
    split_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sample_avg (fun v : Stream y p => f (restore v)),sum_div]
  exact sum_congr rfl fun v _ => by rw [div_div,pow_add,describe_restore]

end Lottery

end UnitaryQFT.Preprocessing.Wired
