import UnitaryQFT.Encoding.Arrays
import UnitaryQFT.Logic.Plan
import UnitaryQFT.Classical.GateList
import UnitaryQFT.Wired.Place

/-! Short reversible computations can be supplied as ordinary gate lists. We enumerate these lists only on subwords. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

variable {A B : Type} [Reg A] [Reg B] {a b c : ℕ}

abbrev Guess (a b c : ℕ) := List (Gate (a+b+(b+c)))

def useGuess (e : Pos A ≃ Fin a) (d : Pos B ≃ Fin b) (c : ℕ) (gs : Guess a b c) :
    Plan A B := Plan.clean (literal (a:=b+c) (joinOrder e d) gs)

theorem guess_cost (e : Pos A ≃ Fin a) (d : Pos B ≃ Fin b) {gs : Guess a b c}
    (h : gs.length ≤ 9*(b+c)) : (useGuess e d c gs).Cost (10*(b+c)) :=
  Plan.clean_cost ((literal_size _ _).mono (by omega))

theorem guess_exists [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : Pos A ≃ Fin a) (d : Pos B ≃ Fin b) {f : A → B} (h : Encoding.Computes f c) :
    ∃ gs : Guess a b c, gs.length ≤ 9*(b+c) ∧ (useGuess e d c gs).Computes f := by
  have hc := Alphabet.of_gates (UnitaryQFT.Encoding.copy_compute h)
  have hw : width B = b := (Fintype.card_congr d).trans (Fintype.card_fin _)
  rw [hw] at hc
  let r := joinOrder e d
  obtain ⟨gs,hg,he⟩ := gate_list_with r hc
  refine ⟨gs,hg,Plan.clean_has (F:=useOn fun x y => xorSubset univ y (f x)) ?_
    (fun _ => Prod.ext rfl (xorSubset_zero _))⟩
  have hh := literal_has (a:=b+c) r gs
  convert hh using 1
  ext i j
  have hi := (initial_holds r (b+c)).injective
  change run gs * move (config r (b+c)) = move (config r (b+c)) * _ at he
  have ht := congrArg (fun M => M (config r (b+c) i) j) he
  dsimp only at ht
  rw [move_col, Matrix.mul_apply] at ht
  simpa only [move, Matrix.of_apply, hi.eq_iff, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, submatrix_apply] using ht.symm

end Small

end UnitaryQFT.Preprocessing.Wired
