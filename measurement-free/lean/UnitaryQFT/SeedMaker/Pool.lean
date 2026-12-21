import UnitaryQFT.SeedMaker.Family

/-! Enumerate only the two short gate lists, the digit string and an integer threshold. No full-size gate list is enumerated. -/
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


def shorter (b : ℕ) :=
  (List.range (b+1)).flatMap fun w => (enumerate w b).map (fun gs => ProductList.mk w gs)

theorem mem_shorter (X : ProductList) :
    X ∈ shorter b ↔ X.width ≤ b ∧ X.gates.length ≤ b := by
  rcases X with ⟨n,l⟩
  simp only [shorter,List.mem_flatMap,List.mem_range,List.mem_map,mem_enumerate,Nat.lt_succ_iff]
  constructor
  · rintro ⟨w,hw,g,hg,h⟩
    cases h
    exact ⟨hw,hg⟩
  · rintro ⟨hw,hg⟩
    exact ⟨_,hw,_,hg,rfl⟩

def scripts (w h t m C : ℕ) : List (Small.Script w h t m C) :=
  enumerate (Small.trialWidth w h t m+1+(1+Small.unitCost C*h)) (Small.limit h C)

def digits (w a : ℕ) : Small.Table w := fun i => a.testBit i.val

def tables (w : ℕ) := (List.range (2^(128*w))).map (digits w)

theorem mem_tables (x : Small.Table w) : x ∈ tables w := by
  let z := (bitsEquiv (128*w)).symm x
  exact List.mem_map.mpr ⟨z.val,List.mem_range.mpr (ZMod.val_lt z),
    (bitsEquiv (128*w)).apply_symm_apply x⟩

def tries (q : f.Valid s w h n t m) : List ProductList :=
  (shorter (f.C*(2*h))).flatMap fun X =>
  (scripts w h t m f.R).flatMap fun gs =>
  (tables w).flatMap fun T =>
  (List.range (2^f.data.precision n (2*h))).map fun k =>
    candidate s q.fits.toRoom f.j X (Small.sampler n q.positive.2.1 T gs) k

theorem mem_tries (q : f.Valid s w h n t m) (Y : ProductList) :
    Y ∈ tries q ↔
      ∃ X ∈ shorter (f.C*(2*h)), ∃ gs ∈ scripts w h t m f.R, ∃ T ∈ tables w,
      ∃ k < 2^f.data.precision n (2*h),
        candidate s q.fits.toRoom f.j X (Small.sampler n q.positive.2.1 T gs) k = Y := by
  simp only [tries,List.mem_flatMap,List.mem_map,List.mem_range]

theorem witness (q : f.Valid s w h n t m) :
    ∃ Y ∈ tries q, ∀ x y, ‖Seed.diagonal s Y.gates x y - χ (x*y)‖ ≤ 1/(2:ℝ)^accuracy s := by
  obtain ⟨X,hx⟩ := f.smaller (2*h) q.fits.word
  obtain ⟨T,gs,hg,hc⟩ := Small.sampler_exists (q.room f.read) q.split q.light q.positive.2.1
  obtain ⟨k,hk,hv⟩ := candidate_guarantee q.split q.fits hx f.inner q.dyadic hc
    (Small.sampler_size q.split q.light q.positive.2.1 T gs) q.width q.accurate
  exact ⟨_,(mem_tries q _).mpr ⟨X,(mem_shorter X).mpr ⟨hx.2.1,hx.2.2.1⟩,gs,
    (mem_enumerate gs).mpr hg,T,mem_tables T,k,hk,rfl⟩,hv.2.2.2⟩

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
