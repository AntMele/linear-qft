import UnitaryQFT.Lottery.Shape
import UnitaryQFT.Lottery.Average

/-! Regroup the sum over all correction terms by first choosing their row labels and then choosing the requested coefficients. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev MatrixOf (y : Form m k) (D : Type) := ∀ i j, Fin (size (tickets (y i) j)) → D
abbrev Stream (y : Form m k) (p : ℕ) := MatrixOf y (Pick p)

def restore {y : Form m k} (x : Stream y p) : ListOf m p k :=
  fun i => assemble p (y i) (x i)

def describe (x : ListOf m p k) : Form m k := fun i => shape (x i)

@[simp] theorem describe_restore {y : Form m k} (x : Stream y p) :
    describe (restore x) = y := funext fun _ => shape_assemble _ _

theorem restore_injective : Function.Injective (fun z : Σ y : Form m k, Stream y p =>
    restore z.2) := by
  rintro ⟨y,x⟩ ⟨z,u⟩ he
  change restore x = restore u at he
  have ht := congrArg describe he
  simp only [describe_restore] at ht
  subst z
  exact congrArg (Sigma.mk y) (funext fun i => assemble_inj (y i) (congrFun he i))

theorem restore_surjective : Function.Surjective (fun z : Σ y : Form m k, Stream y p =>
    restore z.2) := by
  intro u
  choose x hx using fun i => assemble_surj (u i)
  exact ⟨⟨describe u,x⟩,funext hx⟩

theorem split_sum (f : ListOf m p k → ℂ) :
    ∑ u, f u = ∑ y : Form m k, ∑ x : Stream y p, f (restore x) := by
  let e := Equiv.ofBijective _ (show Function.Bijective
    (fun z : Σ y : Form m k, Stream y p => restore z.2)
      from ⟨restore_injective,restore_surjective⟩)
  rw [←e.sum_comp f,Fintype.sum_sigma]
  rfl

theorem three_sum (f : Factor p k → ℕ) (hn : f none = 0) (u : Row p k) :
    (∑ i, f (factor u i)) = apply3 f u := by
  rcases u with _|j|u <;>
    simp [Fin.sum_univ_succ, factor, apply3, hn, add_assoc]

theorem forall_count (u : Ticket k) (z : Sequence p (size u)) :
    count (attach p u z) = size u := by cases u <;> rfl

theorem forall_calls (u : Ticket k) (z : Sequence p (size u)) :
    Strips.calls (attach p u z) = ∑ i, Strips.coins p (z i) := by
  cases u with
  | none => simp [attach,Strips.calls]
  | some j => rfl

theorem forall_bill (u : Ticket k) (z : Sequence p (size u)) :
    bill b (attach p u z) = ∑ i, price k b (z i) := by
  cases u with
  | none => simp [attach,Strips.bill]
  | some j => rfl

theorem linear_length (x : Row p k) :
    apply3 (bill b) x = Strips.length b x := by rcases x with _|j|u <;> rfl

variable {y : Form m k}

def need (y : Form m k) := ∑ i, ∑ j, size (tickets (y i) j)

theorem needed (x : Stream y p) : points (restore x) = need y := by
  rw [points,need]
  refine sum_congr rfl fun i _ => ?_
  rw [←three_sum _ rfl]
  exact sum_congr rfl fun j _ => by rw [restore,factors,forall_count]

theorem rolled (x : Stream y p) :
    rolls (restore x) = ∑ i, ∑ j, ∑ l, Strips.coins p (x i j l) := by
  rw [rolls]
  refine sum_congr rfl fun i _ => ?_
  rw [←three_sum _ rfl]
  exact sum_congr rfl fun j _ => by rw [restore,factors,forall_calls]

theorem paid (x : Stream y p) :
    total b (restore x) = ∑ i, ∑ j, ∑ l, price k b (x i j l) := by
  rw [total]
  refine sum_congr rfl fun i _ => ?_
  rw [←linear_length,←three_sum _ rfl]
  exact sum_congr rfl fun j _ => by rw [restore,factors,forall_bill]

theorem selected (x : Stream y p) : picked (restore x) = Gaps.pop (chosen y) := by
  have h (u : Row p k) : u.isSome = (shape u).isSome := by rcases u with _|j|u <;> rfl
  simp only [picked,Gaps.pop,chosen,h,restore,shape_assemble]

end Lottery

end UnitaryQFT.Preprocessing.Wired
