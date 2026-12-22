import UnitaryQFT.Outer.Batch

/-! Choose the constants before specifying the input width. The generator receives no circuits or phase tables as inputs. -/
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


open Exact.Run

structure Parameters where
  config : SeedMaker.Settings
  z : Setup
  A : ℕ
  C : ℕ
  j : ℕ
  K : ℕ
  start : ℕ
  valid : ∀ p ≥ start,
    let t := SeedMaker.prepare config A C j p
    t.cost ≤ K * quasi 18 (2^p) ∧ t.out.circuits.Valid C ∧
      Recenter.Verified C j p t.out.circuits t.out.output
  fits : ∀ p ≥ start, Ready z C p

theorem parameters : Nonempty Parameters := by
  obtain ⟨r⟩ := SeedMaker.settings
  obtain ⟨z⟩ := setup_exists
  obtain ⟨A,C,j,K,N,h⟩ := SeedMaker.prepared r
  obtain ⟨M,hm⟩ := eventually_atTop.1 (ready z C)
  exact ⟨⟨r,z,A,C,j,K,N+M,fun p hp => h p (by omega),fun p hp => hm p (by omega)⟩⟩

namespace Parameters

variable (r : Parameters)

def inputs (p : ℕ) := SeedMaker.prepare r.config r.A r.C r.j p

def signed (p : ℕ) (hp : r.start ≤ p) :=
  layer (r.fits p hp) r.j (r.inputs p).out.circuits

theorem generated (hp : r.start ≤ p) :
    let t := r.inputs p
    let N := power r.z p
    t.cost ≤ r.K*quasi 18 (2^p) ∧ t.out.circuits.Valid r.C ∧
    Recenter.Verified r.C r.j p t.out.circuits t.out.output ∧
    N ≤ 2^p ∧ Size (r.signed p hp) (gates r.z r.C r.j*2^p) ∧
    Approx (r.signed p hp) (fun x => ((3/4:ℂ)*t.out.output.localPhase.mean ^ N) * ideal x)
      (1/2^(2^p/r.z.group^2)) := by
  obtain ⟨hb,ht,hv⟩ := r.valid p hp
  have hr := r.fits p hp
  exact ⟨hb,ht,hv,hr.mean_count,layer_size hr ht hv,layer_spec hr ht hv⟩

end Parameters

end Outer

end UnitaryQFT.Preprocessing.Wired
