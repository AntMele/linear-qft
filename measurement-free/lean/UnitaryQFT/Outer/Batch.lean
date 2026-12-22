import UnitaryQFT.Outer.Ranges

/-! We use the same subword circuits in each layer of the large transform. For now we keep the common factor given by the mean residual. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Outer

open Inner Encoder Arguments Pivots Calibration Payloads
open Filter Product.Cyclic.Fixed
variable {z : Setup} {p q s n C j b : ℕ}


abbrev Domain (C p : ℕ) := Input (Fin (count p)) (side C p)

def power (z : Setup) (p : ℕ) := Arguments.exponent z.reader (count p)

def gates (z : Setup) (C j : ℕ) := costFactor z.reader C j

def layer (h : Ready z C p) (j : ℕ) (l : Lists (side C p)) : Circuit (Domain C p) :=
  z.generate (Index.fin (count p)) h.space (localList (side C p) j l.product)

variable {T : Lists (side C p)} {w : Recenter.Output (side C p)}

theorem layer_size (h : Ready z C p) (ht : T.Valid C) (hv : Recenter.Verified C j p T w) :
    Size (layer h j T) (gates z C j*2^p) := by
  let i := Index.fin (count p)
  have he := certified (i:=i) (z.matrices i (positive p)) (c:=z.choice)
    h.space.ready ht hv h.divisor_ok (count_le h.large) h.dense
  exact he.1.mono (h.gate_count j)

set_option maxHeartbeats 1500000 in
theorem layer_spec (h : Ready z C p) (ht : T.Valid C) (hv : Recenter.Verified C j p T w) :
    Approx (layer h j T)
      (fun x => ((3/4:ℂ)*w.localPhase.mean ^ power z p) * ideal x)
      (1/2^(2^p/z.group^2)) := by
  let i := Index.fin (count p)
  let M := Classical.choice (z.matrices i (positive p))
  have hr : Pivots.Ready z.choice i (side C p) := h.space.ready
  have he := local_valid hv
  obtain ⟨_,hu,_⟩ := match_table ht hv
  have hb := word_bound p
  have ha := h.side_le
  have hh := batch_aux (i:=i) (z.matrices i (positive p)) hr
    (u:=localList (side C p) j T.product) (L:=w.localPhase) hu (fun y => (he.axis y).2)
  refine ⟨fun x => target M hr (response w.localPhase) x x,?_,?_⟩
  · simpa only [target,batch,diagonal_apply_eq] using hh
  · intro x
    have hu' := target_bound M hr he (by omega) h.dense (by omega)
    have hx := (entry_le_op _ x x).trans hu'
    rw [Matrix.sub_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul] at hx
    exact hx.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) h.precision))

end Outer

end UnitaryQFT.Preprocessing.Wired
