import UnitaryQFT.Compact.Bound
import UnitaryQFT.Replicate.Codec

/-! Pack a record of any specified type into one word before moving it. Each marked row retains its payload and its return address. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}


abbrev Rows (m : ℕ) (A : Type) := Marks m × (Fin m → A)
abbrev Data (m p : ℕ) (A : Type) := Rows m (Word p × A)

def layout (m : ℕ) (e : Pos A ≃ Fin a) : Pos (Rows m A) ≃ Fin (m+m*a) :=
  joinOrder (lineOrder m) (arrOrder (Equiv.refl _) e)

def related (x : Rows m A) (y : Rows n A) (f : (Fin n → B) → (Fin m → B)) : Prop :=
  ∃ e : Active x.1 ≃ Active y.1, ∀ i : Active x.1,
    y.2 (e i).val = x.2 i.val ∧ ∀ t, f t i.val = t (e i).val

def store (e : Codec A a) (x : Rows m A) : Records m a :=
  (x.1,fun i => e.enc (x.2 i))

def fetch (e : Codec A a) (x : Records m a) : Rows m A :=
  (x.1,fun i => e.dec (x.2 i))

def compress (c : Machine) (e : Codec A a) (n : ℕ)
    (x : Rows m A) : Rows (c.size n) A :=
  fetch e (c.shrink n (store e x))

def answers (c : Machine) (l : Codec B b) (n : ℕ)
    (x : Rows m A) (t : Fin (c.size n) → B) : Fin m → B := fun i =>
  l.dec (c.expand m n (x.1,fun j => l.enc (t j)) i)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem delivered (c : Machine) (e : Codec A a) (l : Codec B b) (n : ℕ)
    (x : Rows m A) (h : (support x.1).card ≤ n) :
    related x (compress c e n x) (answers c l n x) := by
  obtain ⟨f,hf⟩ := c.works (b:=b) n (store e x) h
  refine ⟨f,fun i => ⟨?_,fun t => ?_⟩⟩
  · exact (congrArg e.dec (hf i).1).trans (e.left _)
  · exact (congrArg l.dec ((hf i).2 (fun j => l.enc (t j)))).trans
      (l.left _)

end Replicate

end UnitaryQFT.Preprocessing.Wired
