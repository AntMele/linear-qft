import UnitaryQFT.Compact.Network

/-! At one level we need only identify each occupied output with the unique sender. A second payload can then follow the same path in reverse. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


abbrev Active (x : Marks m) := {i // x i = true}

def Preserves (x : Records m w) (y : Records n w)
    (answer : Words n b → Words m b) : Prop :=
  ∃ e : Active x.1 ≃ Active y.1, ∀ i : Active x.1,
    y.2 (e i).val = x.2 i.val ∧ ∀ t, answer t i.val = t (e i).val

theorem Preserves.refl (x : Records m w) :
    Preserves (b:=b) x x id :=
  ⟨Equiv.refl _,fun _ => ⟨rfl,fun _ => rfl⟩⟩

theorem Preserves.trans {x : Records m w} {y : Records n w} {z : Records k w}
    {f : Words n b → Words m b} {g : Words k b → Words n b}
    (h : Preserves x y f) (j : Preserves y z g) : Preserves x z (f ∘ g) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := j
  exact ⟨e.trans d,fun i => ⟨(hd (e i)).1.trans (he i).1,
    fun t => ((he i).2 (g t)).trans ((hd (e i)).2 t)⟩⟩

theorem preserves (a : Ports m n d) (k : ℕ) (x : Records m w)
    (h : ∀ i : Active x.1, ∃ l, paths a k x.1 (i.val,l) = true) :
    Preserves (b:=b) x (move a k x) (back a (paths a k x.1)) := by
  let e (i : Active x.1) := (i.val,(h i).choose)
  have he (i) : paths a k x.1 (e i) = true := (h i).choose_spec
  let f (i : Active x.1) : Active (move a k x).1 :=
    ⟨dest a (e i),occupied (he i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Subtype.ext (congrArg Prod.fst (receiver (he i) (he j) (congrArg Subtype.val hij)))
    · intro j
      obtain ⟨v,hv,hj⟩ := origin (a:=a) (k:=k) (x:=x.1) j.property
      let i : Active x.1 := ⟨v.1,source hv⟩
      exact ⟨i,Subtype.ext ((congrArg (dest a) (sender (he i) hv rfl)).trans hj)⟩
  exact ⟨Equiv.ofBijective f hf,fun i =>
    ⟨at_output x.2 (he i),fun t => at_input t (he i)⟩⟩

end Compact

end UnitaryQFT.Preprocessing.Wired
