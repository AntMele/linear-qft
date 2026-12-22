import UnitaryQFT.Correction.Build

/-! For all sufficiently large dyadic sizes the generator implements the short batch of Appendix D using only the width and fixed constants. -/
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

structure Settings where
  outer : Outer.Parameters
  machine : Machine
  start : ℕ
  ok : outer.start ≤ start
  valid : ∀ p ≥ start, Slot.Fits machine p (side outer.C p)
  slack : ∀ p ≥ start,
    (2:ℝ)^9 * (2^p)^1 * tol (outer.z.group^2) p ≤ tol (2*outer.z.group^2) p

theorem settings : Nonempty Settings := by
  obtain ⟨r⟩ := Outer.parameters
  obtain ⟨u⟩ := Compact.machine
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Slot.sufficient u)
  have hg := r.z.positive
  obtain ⟨m,hm⟩ := eventually_atTop.1 (absorb (r.z.group^2) 9 1 (by positivity))
  refine ⟨⟨r,u,r.start+m+n,by omega,?_,fun _ h => hm _ (by omega)⟩⟩
  intro p hp
  exact hn p (by omega) (short (r.fits p (by omega)))

namespace Settings

variable (a : Settings)

def factor := cost a.outer.z a.machine a.outer.C a.outer.j
def divisor := 2*a.outer.z.group^2

theorem positive : 0 < a.divisor := by
  have hh := a.outer.z.positive
  unfold divisor
  positivity

def run (p : ℕ) (hp : a.start ≤ p) : Circuit (Domain a.outer.C p) :=
  let t := (a.outer.inputs p).out
  build (a.outer.fits p (a.ok.trans hp)) (a.valid p hp) a.outer.j t.circuits t.output

theorem verified (hp : a.start ≤ p) :
    Size (a.run p hp) (a.factor*2^p) ∧ Approx (a.run p hp) ideal (tol a.divisor p) := by
  have h := a.outer.fits p (a.ok.trans hp)
  have hc := a.valid p hp
  obtain ⟨_,hu,hv,hm,_,_⟩ := a.outer.generated (a.ok.trans hp)
  refine ⟨size h hc hu hv,?_⟩
  have hl := joint_approx h hc hu hv
  refine (amplify_half _ (fun _ => norm_χ _) hl (2^p)).weaken ?_
  exact (tail _ (by have := h.large;omega) hm).trans (a.slack p hp)

end Settings

end Correction

end UnitaryQFT.Preprocessing.Wired
