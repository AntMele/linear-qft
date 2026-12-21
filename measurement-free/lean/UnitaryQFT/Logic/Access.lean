import UnitaryQFT.Logic.Plan

/-! Bit selections compose directly. A repeated source bit is simply read at each of its destinations. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B D I : Type} [Reg A] [Reg B] [Reg D] [Fintype I] [DecidableEq I]

@[inline] def access (r : Read A B) (v : Read B D) : Read A D :=
  fun i => Sum.elim Sum.inl r (v i)

@[inline] def bothReads (r : Read A B) (v : Read A D) : Read A (B × D) := Sum.elim r v

@[inline] def leftRead : Read (A × B) A := fun i => .inr (.inl i)
@[inline] def rightRead : Read (A × B) B := fun i => .inr (.inr i)
@[inline] def itemRead (i : I) : Read (I → A) A := fun j => .inr (i,j)
@[inline] def arrayRead (r : I → Read A B) : Read A (I → B) := fun j => r j.1 j.2
@[inline] def blankRead : Read A B := fun _ => .inl false

variable {r : Read A B} {v : Read B D} {t : Read A D}
  {f : A → B} {u : B → D} {w : A → D}

theorem Reads.comp (hv : Reads v u) (hr : Reads r f) :
    Reads (access r v) (fun x => u (f x)) := by
  intro x i
  rw [hv]
  simp only [access]
  cases v i with
  | inl => rfl
  | inr j => exact hr x j

theorem Reads.both (hr : Reads r f) (ht : Reads t w) :
    Reads (bothReads r t) (fun x => (f x,w x)) := by
  rintro x (i|i)
  · exact hr x i
  · exact ht x i

theorem reads_left (A B : Type) [Reg A] [Reg B] :
    Reads leftRead (@Prod.fst A B) := fun _ _ => rfl

theorem reads_right (A B : Type) [Reg A] [Reg B] :
    Reads rightRead (@Prod.snd A B) := fun _ _ => rfl

theorem reads_item (i : I) (A : Type) [Reg A] :
    Reads (itemRead i) (fun x : I → A => x i) := fun _ _ => rfl

theorem reads_array {a : I → Read A B} {F : I → A → B} (h : ∀ i, Reads (a i) (F i)) :
    Reads (arrayRead a) (fun x i => F i x) := fun x j => h j.1 x j.2

theorem reads_blank (A B : Type) [Reg A] [Reg B] :
    Reads blankRead (fun _ : A => zeros B) := fun _ i => at_zero i

end UnitaryQFT.Preprocessing.Wired
