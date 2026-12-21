import UnitaryQFT.Layer.Assemble
import UnitaryQFT.Layer.Unit

/-! The forward table cancels the scale of all transforms at once. The same circuit in reverse gives their adjoints. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

open Calibration BitPlans BitPlans.Code
variable {m j : ℕ} {u : Cuts}


open Outer (count)
variable {C : ℕ} {L : Lists (side C p)} {R : Recenter.Output (side C p)}

variable {M : Compact.Machine} {v : Circuit (Outer.Domain C p)}


theorem usable (hl : L.Valid C) (h : Recenter.Verified C j p L R) (hp : 16 ≤ p) :
    ‖factor R‖ ≤ 1 ∧ factor R ≠ 0 := by
  have ht : R.layer = (tables C j p L).out.2 := congrArg Prod.snd h.original
  constructor
  · have hs := h.base.local_block.bits
    have he := h.base.packed.1
    have hu : R.layer.cuts.Valid (Fourier.resolution p) := ht.symm ▸ h.base.selector
    rw [computed hl h,←Fourier.output_eval _ hs he hu]
    exact Fourier.contract _ hs he hu
  · unfold factor
    rw [ht]
    exact Correction.nonzero h.base.forward.close (by omega)

abbrev Inputs (C p : ℕ) := Fin (count p) → Word (side C p)

def build (h : Slot.Fits M p (side C p)) (v : Circuit (Outer.Domain C p))
    (L : Lists (side C p)) (R : Recenter.Output (side C p)) :=
  let inverse := Slot.build (Inputs C p) h ⟨R.forward,R.argument⟩ (count p)
  let e := arrOrder (Equiv.refl (Fin (count p))) (wordOrder (side C p))
  Inner.normalize e (seq (group v L R) inverse) (2^p) (cutoff (2^p))

def gates (M : Compact.Machine) (C g : ℕ) :=
  891*(constant C g+Slot.gates M+450+65)+129

theorem size (h : Slot.Fits M p (side C p)) (hv : Size v (g*2^p)) (hl : L.Valid C)
    (hp : 16 ≤ p) (R : Recenter.Output (side C p)) :
    Size (build h v L R) (gates M C g * 2^p) := by
  refine (Inner.normalize_size _ ((group_size hv hl hp h.short R).seq
    (Slot.size h _ _)) _ _).mono ?_
  have hh : 0 < 2^p := by positivity
  unfold gates
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem close (h : Slot.Fits M p (side C p)) (hv : Close v (productLayer _ _) d)
    (hl : L.Valid C) (hr : Recenter.Verified C j p L R) (hp : 16 ≤ p) :
    Close (build h v L R) (copies (count p) (qft (side C p)))
      (10*(6*d+(12*(count p:ℝ)+Select.slots p+1)/2^(2^p)+2/2^(2^p))) := by
  have hi := Slot.approx (A:=Inputs C p) (t:=⟨R.forward,R.argument⟩) h hr.forward (Outer.count_le hp)
  have hu := copies_iso (count p) (qft_iso (side C p))
  obtain ⟨ha,hb⟩ := usable hl hr hp
  have hh := (group_close hv hl hr).cancel hu (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) ha)
    (pow_ne_zero _ hb) hi
  exact hh.unit hu _ _

end Layer

end UnitaryQFT.Preprocessing.Wired
