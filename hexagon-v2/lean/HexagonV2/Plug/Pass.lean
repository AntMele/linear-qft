import HexagonV2.Plug.Layer
import HexagonV2.Plug.Select

/-!
# One pass with all the short QFTs replaced

The tests use separate flags on the input and the output. The
additional error in the whole pass is the sum of three batch errors,
including the inverse transforms on the offsets.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}
open HexagonV2.Correction UnitaryQFT.Taylor
variable {r d l p k : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

attribute [local instance] Correction.seqDec

def markLayer (D : Device (Data q g)) (r : ℕ) :=
  ((D.left Flags).before (perm (mark fun a : Data q g =>
    (!(decide (allowed (2^r) a.2)),false)))).after
      (perm (mark fun b : Data q g => (false,!(decide (valid (2^r) b.2)))))

theorem markLayer_correct {D : Device (Data q g)}
    (h : D.implements (circuit (2^q) g) η) (r : ℕ) :
    (markLayer D r).implements (markOffsets q r g) η :=
  ((h.left _).before (perm_iso _)).after (perm_iso _)

def runTests (D : Device (Data q g)) (r d : ℕ) :=
  let T := tests q r g
  select (markLayer D r) (passes d T.input) (passes d T.output) (T.weight d)

def runInverse (E : Device (ListWord (Fin g) q)) (r d : ℕ) :=
  ((((offset E).left Flags).left Flags).left (Choices q r g d)).back

def pass (D : Device (ListWord (Fin g) (q*2))) (E : Device (ListWord (Fin g) q))
    (hg : 0 < g) (r d : ℕ) : Device (Work q r g d) :=
  (runTests (layer D E hg) r d).seq (runInverse E r d)

theorem pass_correct {D : Device (ListWord (Fin g) (q*2))} {E : Device (ListWord (Fin g) q)}
    (hd : D.implements (transform (Fin g) (q*2)) η) (he : E.implements (transform (Fin g) q) η)
    (hg : 0 < g) (r d : ℕ) :
    (pass D E hg r d).implements (onePass q r g d) (3*η) := by
  rw [show 3*η = η+η+η by ring]
  exact Device.seq_correct
    (select_correct (markLayer_correct (layer_correct hd he hg) r) _ _ _)
    ((((offset_correct he).left _).left _).left _).back

end HexagonV2.Plug
