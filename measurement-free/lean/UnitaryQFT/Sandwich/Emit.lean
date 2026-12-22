import UnitaryQFT.Sandwich.Error
import UnitaryQFT.Amplifier.Generate

/-! Compilation uses the physical wire order of the short-transform theorem. It preserves the matrix of the zero block exactly, including its global phase. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

open Payment
variable {c₀ : Compact.Machine} {N : ℕ}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

open Filter Outer
open Dyadic (wordWidth pairIndex)
open Correction (tol)
variable {u : Layer.Settings}

def list (v : Circuit (Word N)) : Listing.Source N :=
  ⟨v.aux,Wired.compile v (wordOrder N)⟩

theorem list_block {v : Circuit (Word N)} {X : Sq (Word N)} (hv : Has v X) :
    Amplifier.block N (list v).workBits (list v).gates = X := by
  ext x y
  rw [Amplifier.block_entry,line_eq]
  exact congrFun (congrFun (hv.compile (wordOrder N)) x) y

def emit (h : Valid u p) : Listing.Source (2^p) :=
  h.plan.width ▸ list (scaled h.plan)

theorem relabel {M N G k : ℕ} (h : M = N) {v : Circuit (Word M)}
    (hs : Size v (G*N)) (hc : Close v (targetScale • qft M) (1/(2:ℝ)^k)) :
    Amplifier.Raw (h ▸ list v) G k := by
  subst N
  obtain ⟨X,hx,he⟩ := hc
  refine ⟨hs.space,hs.compile (wordOrder M),?_⟩
  rw [list_block hx]
  exact he

theorem emit_verified (h : Valid u p) :
    Amplifier.Raw (emit h) (cost u) (2^p/divisor u) :=
  relabel h.plan.width (verified h).1 (verified h).2

end Sandwich

end UnitaryQFT.Preprocessing.Wired
