import UnitaryQFT.Panels.TestAll
import UnitaryQFT.Panels.Average

/-! All labels, multiplicities and replicated windows fit in linear space. We package the estimates separately from the circuit so the bounds are reusable on both sides. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Panels

open Probes BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff


abbrev Tokens (c : Machine) (p : ℕ) := Choices c (levelOf p) (depthOf p) p
abbrev Source (p : ℕ) := BatchRows (intervalsOf p) p (Views (2*size p))
abbrev Input (c : Machine) (p : ℕ) := Source p × Tokens c p
def tokenOrder (c : Machine) (p : ℕ) :=
  arr (arr (labelPins p) (2^depthOf p)) (rows c (levelOf p))
def sourceOrder (p : ℕ) := batchPins (fieldCodec (2*size p)) (intervalsOf p) p
def inputOrder (c : Machine) (p : ℕ) := joinOrder (sourceOrder p) (tokenOrder c p)

def tokenWidth (c : Machine) (p : ℕ) := rows c (levelOf p) * (2^depthOf p*(p+(p+(1+1))))
def panelWidth (c : Machine) (p : ℕ) :=
  let n := rows c (levelOf p)
  let w := 2*size p
  n + n*(p+(p+(w+(w+w)))) + tokenWidth c p
def sourceWidth (p : ℕ) :=
  let w := 2*size p
  intervalsOf p*p + intervalsOf p*(w+(w+w))

theorem suitable (p : ℕ) : 2*size p+(2*size p+2*size p) ≤ 10*2^Select.smallWidth p := by
  unfold size;omega

theorem intervals_ok (h : Aligned.Ready c p) : intervalsOf p*size p = 2^p := by
  rw [intervalsOf,size,←pow_add,h.blocks.split]

theorem wide (h : Aligned.Ready c p) : p ≤ size p := by unfold size;exact h.blocks.width

theorem token_le (h : Aligned.Ready c p) :
    tokenWidth c p ≤ c.ratio*24*2^p := by
  have he := ledger_width h
  have ht := Nat.mul_le_mul_left (rows c (levelOf p)*2^depthOf p) h.blocks.positive
  unfold tokenWidth
  ring_nf at he ht ⊢
  omega

theorem source_le (h : Aligned.Ready c p) : sourceWidth p ≤ 7*2^p := by
  have he := intervals_ok h
  have ht := Nat.mul_le_mul_left (intervalsOf p) (wide h)
  unfold sourceWidth
  dsimp only
  ring_nf at he ht ⊢
  omega

theorem panel_le (h : Aligned.Ready c p) : panelWidth c p ≤ c.ratio*100*2^p := by
  have ha : rows c (levelOf p)*size p ≤ c.ratio*8*2^p := by unfold size; exact windows_width h
  have hb := Nat.mul_le_mul_left (rows c (levelOf p)) (wide h)
  have hc := Nat.mul_le_mul_left (rows c (levelOf p)) h.blocks.positive
  have ht := token_le h
  unfold panelWidth
  dsimp only
  ring_nf at ha hb hc ht ⊢
  omega

end Panels

end UnitaryQFT.Preprocessing.Wired
