import UnitaryQFT.Omitted.Registers
import UnitaryQFT.Tiles.Compose

/-! Conditioning a diagonal circuit on a computed flag preserves its entrywise error. On the other branch we apply the identity. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

variable [Reg A] [Fintype A] [DecidableEq A] {f : A → ℂ} {b : A → Bool} {δ : ℝ}

@[inline] def guard (x : Wide.Net f δ g) (e : Pos A ≃ Fin m) (t : Code b n) (hd : 0 ≤ δ) :
    Wide.Net (fun z => if b z then f z else 1) δ (76*g+608*(9*n+630)+26) :=
  ⟨whenSet e (Block.sign t).circuit x.circuit, by
    obtain ⟨v,hv,he⟩ := x.works
    refine ⟨_,whenSet_has (Block.sign t).works hv e,?_⟩
    intro z
    cases hb : b z
    · simpa [hb] using hd
    · simpa [hb] using he z,whenSet_size (Block.sign t).cost x.cost e⟩

@[inline] def filter (x : Wide.Net f δ g) (e : Pos A ≃ Fin m) (t : Code b n) :
    Wide.Net (fun z => if b z then f z else 0) δ (9*n+810+g) := by
  refine Wide.Net.same (Tiles.attach (Block.test t) x e) ?_
  intro z
  cases b z <;> simp

end Omitted

end UnitaryQFT.Preprocessing.Wired
