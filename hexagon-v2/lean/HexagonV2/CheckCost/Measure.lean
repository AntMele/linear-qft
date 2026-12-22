import HexagonV2.Arithmetic.Report
import HexagonV2.Physical.Index
import HexagonV2.Physical.Literal
import HexagonV2.Erase.Family

/-!
# A coherent test of all proposed word labels

The index y is itself quantum data. Both linear maps are implemented
coherently, including the comparison that writes the rejection bit.
-/

noncomputable section
namespace HexagonV2.CheckCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def prepG (u v s g k : ℕ) :=
  v*(s*9)+(37*g+7*(u*(378*s+10)))+v*(7*k)
def prepD (s d k : ℕ) :=
  9+(16*d+18+7*(378*s+9))+7*k

theorem prep {U : Sq (Word s × Word a)}
    (hu : Builds U k k) (he : Computes (encode (s:=s) Eᵀ) g d) :
    Builds (beforeFlag E U)
      (prepG (Fintype.card I) (Fintype.card J) s g k) (prepD s d k) := by
  have hh := (((word_hadamards s).left (Word a)).copies J).right (ListWord I s)
  have hk := (kick_cost (R:=Word a) he).builds
  have hm := (hu.adjoint.copies J).right (ListWord I s)
  exact (hh.seq hk).seq hm

def gateBound (u v s a g k M : ℕ) :=
  let w := prepG u v s g k
  w+(18*costG g M v (s+a)+7*w)

def depthBound (v s a d k M : ℕ) :=
  let w := prepD s d k
  w+(8*costD d M v (s+a)+9+7*w)

theorem measured {U : Sq (Word s × Word a)} (hc : Tester M) (hu : Builds U k k)
    (he : Computes (encode (s:=s) E) g d) (ht : Computes (encode (s:=s) Eᵀ) g d) :
    Chosen (fromProbes E t (0:Word a) U).unitary
      (gateBound (Fintype.card I) (Fintype.card J) s a g k M)
      (depthBound (Fintype.card J) s a d k M) := by
  have hf := reject (R:=Word a) (t:=t) he hc
  rw [width_word,zeros_word] at hf
  let f := fun y : ListWord I s => fun z : Arena I J s (Word a) =>
    accept t (encode E y) (0:Word a) z.2
  have hx := Chosen.flagBlock (f:=f) hf (prep hu ht)
  exact hx.reindex (Wiring.assoc (ListWord I s) (Probes J s (Word a)) Bool).symm

end HexagonV2.CheckCost
