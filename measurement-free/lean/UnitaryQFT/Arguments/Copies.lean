import UnitaryQFT.Arguments.Phase
import UnitaryQFT.Encoder.Codes

/-! Each of the three encoders reads one group. An edge from its output goes to a row of the next group. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {R O : Type} [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O] {a : ℕ}

def reverseNet (c : Net R O) : Net O R := ⟨c.back,c.go⟩

theorem reverse_prints {c : Net R O} {M : Matrix O R ℤ} (hc : c.Prints M a) :
    (reverseNet c).Prints Mᵀ a := by
  refine ⟨⟨hc.arithmetic.2,?_⟩,hc.transpose,?_,hc.second,hc.first⟩
  · rw [transpose_transpose]; exact hc.arithmetic.1
  · rw [transpose_transpose]; exact hc.direct

def group (r : Index R) : Index (Encoding.Group R) := (Index.mk 2 finTwoEquiv).prod r

def tripled (o : Index O) := o.sum (o.sum o)

def block (r : Index R) (c : Net (Encoding.Group R) O) (i : Fin 3) : Net (Groups R) O :=
  (reverseNet (Net.inject (group r) (includeGroup i))).link (group r) c

def three (r : Index R) (o : Index O) (c : Net (Encoding.Group R) O) :
    Net (Groups R) (ThreeRows O) :=
  Net.split (Encoder.groupIndex r) o (o.sum o) (block r c 0)
    (Net.split (Encoder.groupIndex r) o o (block r c 1) (block r c 2))

theorem three_prints (r : Index R) (o : Index O) {c : Net (Encoding.Group R) O}
    {M : Matrix O (Encoding.Group R) ℤ} (hc : c.Prints M a) :
    (three r o c).Prints (allGroups M) (48*r.count+3*a+5*o.count) := by
  have hp (i : Fin 3) : (block r c i).Prints (Encoding.part M i)
      ((group r).count+a+(group r).count) :=
    (reverse_prints (Net.inject_prints (group r) (includeGroup i))).link hc _
  refine ((hp 0).split ((hp 1).split (hp 2) (Encoder.groupIndex r) o o)
    (Encoder.groupIndex r) o (o.sum o)).mono ?_
  simp only [Encoder.groupIndex,Index.fin,Index.prod,Index.sum,group]
  omega

def loopTo (p : O → R) : ThreeRows O → Groups R :=
  Sum.elim (fun x => (1,true,p x))
    (Sum.elim (fun x => (2,true,p x)) (fun x => (0,true,p x)))

def repeatNet (o : Index O) (p : O → R) : Net (Groups R) (ThreeRows O) :=
  Net.edges (tripled o) (loopTo p) id

theorem repeat_prints (o : Index O) (p : O → R) :
    (repeatNet o p).Prints (repeatRows (repeatNext p)) (tripled o).count := by
  apply Net.Incidence.prints _ _ ((tripled o).card ▸ repeat_both (repeatNext p))
  intro j i
  rw [sum_eq_single j]
  · change (if repeatNext p j = i then _ else _) =
      if j = j ∧ i = repeatNext p j then _ else _
    simp [eq_comm]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

end Arguments

end UnitaryQFT.Preprocessing.Wired
