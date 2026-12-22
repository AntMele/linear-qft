import UnitaryQFT.SeedMaker.Probe
import UnitaryQFT.Bootstrap.Work

/-! The algorithm returns the first accepted list. We include all trials in the running time even when the first one succeeds. -/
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

open Calibration Exact
variable {A : Data s}


def check (s : ℕ) (Y : ProductList) := (probe s Y.gates).out

def chosen (q : f.Valid s w h n t m) : ProductList :=
  ((tries q).find? (check s)).getD ⟨0,[]⟩

theorem chosen_fits (q : f.Valid s w h n t m) : (chosen q).Fits s f.budget := by
  unfold chosen
  cases hx : (tries q).find? (check s) with
  | none =>
    obtain ⟨Y,hY,hy⟩ := witness q
    apply False.elim
    apply List.find?_eq_none.mp hx Y hY
    rw [check,probe_out]
    exact (criteria _ q.source).1 hy
  | some Y =>
    obtain ⟨hl,hu,hg⟩ := candidate_size q (List.mem_of_find?_eq_some hx)
    have hh := List.find?_some hx
    rw [check,probe_out] at hh
    exact ⟨hl,hu,hg,(criteria _ q.source).2 hh⟩

/-- A full scan with an allowance for writing the trial lists and their wire indices. -/
def scanCost (q : f.Valid s w h n t m) :=
  ((tries q).map fun Y =>
    (probe s Y.gates).cost + 65536*(widthBound f.budget s)^6).sum

def exponent (f : Family) := rate f*f.multiplier+33*(f.budget+300)

theorem scan_bound (q : f.Valid s w h n t m) : scanCost q ≤ 2^(exponent f*s) := by
  let B := widthBound f.budget s
  have hs := q.source
  have hb : B = f.budget*s+300*s := by unfold B widthBound;ring
  have hh : 65536*B^6 ≤ 2^(32*B) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=B)).le 6)).trans
    rw [show (65536:ℕ) = 2^16 by decide, ←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [exponent,add_mul,mul_assoc,mul_assoc 33,←q.scale,pow_add]
  refine (total_le _ _ ?_).trans (Nat.mul_le_mul_right _ (trials q))
  intro Y hY
  obtain ⟨hl,hu,hg⟩ := candidate_size q hY
  apply (Nat.add_le_add (single Y.gates (by omega) hl hu hg) hh).trans
  change 2^(32*B)+2^(32*B) ≤ 2^(33*B)
  rw [←mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
