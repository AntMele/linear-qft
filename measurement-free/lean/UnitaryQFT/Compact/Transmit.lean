import UnitaryQFT.Compact.Schedule

/-! The computed routing bits select the payloads. Modular addition places each selected word in its destination in a single pass. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

open Code
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype E] [DecidableEq E]


abbrev Bus (E I : Type) (w : ℕ) := (E → Bool) × (I → Word w)

def message (e : E) (i : I) (x : Bus E I w) : Word w :=
  if x.1 e then x.2 i else 0

def transmit (u : E → I) (v : E → J) (x : Bus E I w) (j : J) :=
  ∑ e, if j = v e then message e (u e) x else 0

def maskCode (w : ℕ) (e : E) (i : I) :
    Code (message (w:=w) e i) (500*w) := by
  let c := vector (Index.fin w)
    (v:=fun j (x : Bus E I w) => x.1 e && bit (x.2 i) j.val) (n:=6+6+39)
    (fun j => (wire (A:=Bus E I w) (Sum.inl (e,()))).meet
      (wire (A:=Bus E I w) (Sum.inr (i,j))))
  refine ((c.thenDo (flags (Index.fin w)) (toWord (Index.fin w))).same
    (v:=message e i) ?_).weaken ?_
  · intro x
    apply (bitsEquiv w).injective
    simp only [Index.fin,Equiv.apply_symm_apply,Equiv.refl_apply]
    funext j
    cases hx : x.1 e <;> simp [message,hx,bitsEquiv_apply]
  · simp only [Index.fin]; omega

def transmitCode (w : ℕ) (e : Index E) (u : E → I) (v : E → J) :
    Code (transmit (w:=w) u v) (e.count*(4700*w+1)) := by
  let c := gather e (wordOrder w) (v:=fun i => message (w:=w) i (u i))
    (fun i => maskCode w i (u i))
  let t : Code (fun x : E → Word w => fun j => ∑ i, if j = v i then x i else 0)
      (e.count*(133*w+1)) :=
    ⟨distribute w e v (fun i j => .inr (i,j)),distribute_has e v
      (fun i => reads_item i _),distribute_cost ..⟩
  refine ((c.thenDo (e.bits w) t).same (v:=transmit u v) (by intro x;rfl)).weaken ?_
  ring_nf; omega

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq E] in
theorem delivered {e : E} {u : E → I} {v : E → J} (x : Bus E I w)
    (he : x.1 e = true) (h : ∀ i, x.1 i = true → v e = v i → e = i) :
    transmit u v x (v e) = x.2 (u e) := by
  rw [transmit,sum_eq_single e]
  · simp [message,he]
  · intro i _ hi
    by_cases h' : x.1 i = true
    · exact if_neg (fun hw => hi (h i h' hw).symm)
    · simp [message,h']
  · simp

end Compact

end UnitaryQFT.Preprocessing.Wired
