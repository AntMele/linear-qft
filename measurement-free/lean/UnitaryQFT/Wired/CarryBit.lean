import UnitaryQFT.Wired.Toggle
import LinearQFT.Circuit.Adder

/-! The two three-wire operations in the ripple-carry adder. Each consists of two CNOTs and a Toffoli. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Resource
namespace Ripple

def x : Pos Three := Sum.inl (Sum.inl ())
def y : Pos Three := Sum.inl (Sum.inr ())
def z : Pos Three := Sum.inr ()

def first : Circuit Three := toggle x y (by decide)
def second : Circuit Three := toggle x z (by decide)
def last : Circuit Three := toggle z y (by decide)
def majStep : Circuit Three := double y z x (by decide) (by decide) (by decide)
def up := seq (seq first second) majStep
def down := seq (seq majStep second) last

theorem first_has : Has first (move Adder.firstSecond) := by
  refine toggle_has _ (fun _ => rfl) ?_
  rintro a ((⟨⟩|⟨⟩)|⟨⟩) h <;> first | rfl | exact False.elim (h rfl)

theorem second_has : Has second (move Adder.firstLast) := by
  refine toggle_has _ (fun _ => rfl) ?_
  rintro a ((⟨⟩|⟨⟩)|⟨⟩) h <;> first | rfl | exact False.elim (h rfl)

theorem last_has : Has last (move Adder.lastSecond) := by
  refine toggle_has _ (fun _ => rfl) ?_
  rintro a ((⟨⟩|⟨⟩)|⟨⟩) h <;> first | rfl | exact False.elim (h rfl)

theorem step_has : Has majStep (move Adder.majorityStep) := by
  refine double_has _ _ _ (fun _ => rfl) ?_
  rintro a ((⟨⟩|⟨⟩)|⟨⟩) h <;> first | rfl | exact False.elim (h rfl)

theorem up_has : Has up (move Adder.maj) :=
  (first_has.thenMove second_has).thenMove step_has

theorem down_has : Has down (move Adder.uma) :=
  (step_has.thenMove second_has).thenMove last_has

theorem up_size : Size up 39 := ⟨Nat.zero_le _,fun _ => le_rfl⟩
theorem down_size : Size down 39 := ⟨Nat.zero_le _,fun _ => le_rfl⟩

end Ripple

end UnitaryQFT.Preprocessing.Wired
