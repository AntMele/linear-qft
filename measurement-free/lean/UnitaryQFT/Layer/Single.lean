import UnitaryQFT.Layer.Bound
import UnitaryQFT.Logic.Slot

/-! Indexing a circuit at a single register of an array requires no routing gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

def one (i : I) (c : Circuit A) : Circuit (I → A) :=
  view (left c ({j // j ≠ i} → A)) (reinsert i (Pos A))

omit [Fintype A] [DecidableEq A] in
theorem one_size (hc : Size c g) (i : I) : Size (one i c) g :=
  (hc.left _).view _

omit [Fintype A] in
theorem one_has (hc : Has c X) (i : I) :
    Has (one i c) (parallel fun j : I => if j = i then X else 1) := by
  convert (hc.left _).view (Equiv.funSplitAt i A) (reinsert i (Pos A))
    (by rintro x (j|j) <;> rfl) using 1
  ext x y
  let f (z : I → A) := fun j : {j // j ≠ i} => z j.val
  change (∏ j, (if j = i then X else (1:Sq A)) (x j) (y j)) =
    onLeft X _ (x i,f x) (y i,f y)
  rw [onLeft_apply]
  by_cases he : f x = f y
  · rw [if_pos he,prod_eq_single i]
    · simp
    · intro j _ hj
      have hh : x j = y j := congrFun he ⟨j,hj⟩
      rw [if_neg hj, Matrix.one_apply, if_pos hh]
    · simp
  · rw [if_neg he]
    obtain ⟨⟨j,hj⟩,hne⟩ := Function.ne_iff.mp he
    change x j ≠ y j at hne
    exact prod_eq_zero (mem_univ j) (by simp [hj,hne])

end Layer

end UnitaryQFT.Preprocessing.Wired
