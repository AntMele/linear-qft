import UnitaryQFT.Correction.Cancel

/-! A single signed batch followed by a single coherent inverse and a three-call amplification. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Correction

open Inner Encoder Arguments Pivots Calibration Payloads Compact
open Filter Product.Cyclic.Fixed LinearQFT.Compiler
variable {c : Machine} {z : Setup} {p q s n C j b m d : ℕ}

open Outer (Domain count power)
variable {L : Lists (side C p)} {r : Recenter.Output (side C p)}

theorem short (h : Outer.Ready z C p) : side C p ≤ p := by
  have ha := (subword_bounds h.divisor_ok).2.1
  have hh : 2 ≤ divisor (Seed.exponent C) := by unfold divisor;omega
  have ht := Nat.mul_le_mul_right (side C p) hh
  change _ * side C p ≤ _ at ha
  omega

theorem mean_nonzero (h : Outer.Ready z C p) (hr : Recenter.Verified C j p L r) :
    r.localPhase.mean ≠ 0 := by
  have he := hr.base.mean.close
  have hh := congrArg Prod.fst hr.original
  change r.localPhase = _ at hh
  rw [hh]
  exact nonzero he (by have := h.large;omega)

def cost (z : Setup) (c : Machine) (C j : ℕ) :=
  891*(Outer.gates z C j+Slot.gates c+450+65)+129

def joint (h : Outer.Ready z C p) (hc : Slot.Fits c p (side C p))
    (j : ℕ) (L : Lists (side C p)) (r : Recenter.Output (side C p)) :=
  seq (Outer.layer h j L)
    (Slot.build (Domain C p) hc ⟨r.mean,r.argument⟩ (power z p))

def build (h : Outer.Ready z C p) (hc : Slot.Fits c p (side C p))
    (j : ℕ) (L : Lists (side C p)) (r : Recenter.Output (side C p)) :=
  Inner.normalize (pairOrder (Index.fin (count p)) (side C p))
    (joint h hc j L r) (2^p) (cut (2^p))

theorem size (h : Outer.Ready z C p) (hc : Slot.Fits c p (side C p))
    (hL : L.Valid C) (hr : Recenter.Verified C j p L r) :
    Size (build h hc j L r) (cost z c C j*2^p) := by
  refine (normalize_size _ ((Outer.layer_size h hL hr).seq
    (Slot.size hc _ _)) _ _).mono ?_
  have hp : 0 < 2^p := by positivity
  unfold cost
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

theorem joint_approx (h : Outer.Ready z C p) (hc : Slot.Fits c p (side C p))
    (hL : L.Valid C) (hr : Recenter.Verified C j p L r) :
    Approx (joint h hc j L r) (fun x => (189/256:ℂ)*ideal x)
      (tol (z.group^2) p + (12*(power z p:ℝ)+Select.slots p+1)/2^(2^p)) := by
  have hi := Slot.approx (A:=Domain C p) (t:=⟨r.mean,r.argument⟩) hc hr.mean h.mean_count
  exact cancel (pairOrder (Index.fin (count p)) (side C p)) (fun _ => norm_χ _)
    (Arguments.local_valid hr).mean_norm (mean_nonzero h hr) (Outer.layer_spec h hL hr) hi

end Correction

end UnitaryQFT.Preprocessing.Wired
