import UnitaryQFT.Layer.Transform

/-! Match the emitted transforms to the forward factor in the inverse table and bound the whole batch by a constant times the width. -/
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


def group (v : Circuit (Outer.Domain C p)) (L : Lists (side C p))
    (R : Recenter.Output (side C p)) := transform L.fourier v R.layer.cuts (Fourier.resolution p)

noncomputable def factor (R : Recenter.Output s) := eval R.layer.poly R.layer.exp

theorem computed (hl : L.Valid C) (h : Recenter.Verified C j p L R) :
    factor R = gamma (R.layer.cuts.val (Fourier.resolution p) * overlap (Fourier.core L.fourier)) := by
  have hs := h.base.local_block.bits
  have he := h.base.packed.1
  have hu : R.layer.cuts.Valid (Fourier.resolution p) := by
    have hh := congrArg Prod.snd h.original
    change R.layer = _ at hh
    rw [hh]
    exact h.base.selector
  have ht : R.layer = (Fourier.runPlan L.fourier (Fourier.resolution p)).out :=
    congrArg Prod.snd h.original
  rw [Fourier.plan_eq _ hs he (by have := (Fourier.resolution_bound p).1;omega) hl.overlap] at ht
  unfold factor
  rw [ht] at hu ⊢
  exact Fourier.output_eval _ hs he hu

variable {v : Circuit (Outer.Domain C p)}

theorem group_close (hv : Close v (productLayer _ _) d) (hl : L.Valid C)
    (h : Recenter.Verified C j p L R) :
    Close (group v L R) ((factor R)^count p • copies (count p) (qft (side C p))) (6*d) := by
  have ht : R.layer = (tables C j p L).out.2 := congrArg Prod.snd h.original
  rw [computed hl h]
  exact transform_close L.fourier hv (by rw [ht];exact h.base.selector)

def constant (C g : ℕ) := 1000000000*(C+g+1)

theorem group_size (hv : Size v (g*2^p)) (hl : L.Valid C) (hp : 16 ≤ p)
    (hs : side C p ≤ p) (R : Recenter.Output (side C p)) :
    Size (group v L R) (constant C g*2^p) := by
  apply (transform_size L.fourier hv _ _).mono
  have hu := Outer.word_bound p
  have hb : side C p ≤ Dyadic.wordWidth p := by omega
  have hc := hl.allocated.trans (Nat.mul_le_mul_left C hb)
  have he := hl.fourier_length.trans (Nat.mul_le_mul_left C hb)
  rw [←Outer.packed hp]
  unfold constant expense Fourier.resolution
  have hx := Nat.mul_le_mul_left (count p) hc
  have hy := Nat.mul_le_mul_left (count p) he
  have hz := Nat.mul_le_mul_left (count p) hb
  have hi := Nat.mul_le_mul_left (count p) (show 1 ≤ Dyadic.wordWidth p by omega)
  ring_nf at hx hy hz hi ⊢
  omega

end Layer

end UnitaryQFT.Preprocessing.Wired
