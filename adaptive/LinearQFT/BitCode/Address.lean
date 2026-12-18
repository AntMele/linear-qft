import LinearQFT.BitCode.Fields
import LinearQFT.BitCode.Evaluate
import LinearQFT.Expanders.Family

/-! The low bits of a column and the ten port bits select a fixed affine map. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Lookup
open Expanders Block

abbrev Tag (r : ℕ) := Label r × Expanders.Port

def unpack (r : ℕ) (u : (Unit × Fin (2^10)) × Fin (2^(96*r))) : Tag r :=
  ((labelIndex r).symm (Fin.cast (slots_power r).symm u.2),portIndex.symm u.1.2)

def maps {r : ℕ} (q : Tag r) := Affine.forms (q.1 q.2.1)

def rest (a v : ℕ) := (encode v).drop a

variable {p r : ℕ}

theorem column_value (z : Column p r) :
    (leftIndex p r z).val = (labelIndex r z.2).val +
      2^(96*r) * (pointIndex p z.1).val := by
  rw [← slots_power]; rfl

theorem label_bits (z : Column p r) :
    (leftIndex p r z).val % 2^(96*r) = (labelIndex r z.2).val := by
  rw [column_value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [← slots_power]
  exact (labelIndex r z.2).isLt

theorem center_bits (z : Column p r) :
    val (rest (96*r) (leftIndex p r z).val) = (pointIndex p z.1).val := by
  rw [rest,pad_div _ _ _ (val_encode _),column_value,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt, zero_add]
  rw [← slots_power]
  exact (labelIndex r z.2).isLt

theorem word_bits (a : Expanders.Port) :
    (portIndex a).val % 2^10 = (portIndex a).val :=
  Nat.mod_eq_of_lt (portIndex a).isLt

theorem fields (z : Column p r) (a : Expanders.Port) :
    unpack r (((),⟨(portIndex a).val % 2^10, Nat.mod_lt _ (by decide)⟩),
      ⟨(leftIndex p r z).val % 2^(96*r),Nat.mod_lt _ (by positivity)⟩) = (z.2,a) := by
  refine Prod.ext ((labelIndex r).injective ?_) (portIndex.injective ?_)
  · simp only [unpack,Equiv.apply_symm_apply]
    exact Fin.ext (label_bits z)
  · simp only [unpack,Equiv.apply_symm_apply]
    exact Fin.ext (word_bits a)

theorem calculated (z : Column p r) (a : Expanders.Port) :
    blend p ((maps (z.2,a)).1.eval z.1.1.val z.1.2.val)
      ((maps (z.2,a)).2.eval z.1.1.val z.1.2.val) =
      pad (p*2) (pointIndex p (endpoint a.1 z)).val := by
  rw [← index_nat]
  change pad _ (pointIndex p (Affine.run p _ _ (Affine.forms (z.2 a.1)))).val = _
  rw [Affine.apply_forms]
  simp [endpoint]

end Lookup

end LinearQFT.BitCode
