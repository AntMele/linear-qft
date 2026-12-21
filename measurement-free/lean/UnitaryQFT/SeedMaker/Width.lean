import UnitaryQFT.SeedMaker.Count

/-! A trial can be incorrect, but even a rejected trial uses only linearly many wires and gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace SeedMaker

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Inner
open Filter
variable {w h n t m s d a b K C : ℕ} {z : Setup}

open Bootstrap Search
variable {f : Family}


theorem candidate_size (q : f.Valid s w h n t m) {Y : ProductList} (hY : Y ∈ tries q) :
    2*s ≤ Y.width ∧ Y.width ≤ f.budget*s ∧ Y.gates.length ≤ f.budget*s := by
  obtain ⟨X,hx,gs,_,T,_,k,_,rfl⟩ := (mem_tries q Y).mp hY
  have ht := Small.sampler_size q.split q.light q.positive.2.1 T gs
  have hs : Inner.Sized X (2*h) f.C := (mem_shorter X).mp hx
  have hv := export_size q.width (combined_size q.split q.fits hs ht f.j k)
  have he : f.budget*s = (ratio f.data f.C f.j (Small.rate f.R)+100)*w := by
    rw [Family.budget,mul_assoc,←q.scale]
    rfl
  rw [he]
  exact hv

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
