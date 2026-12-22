import UnitaryQFT.SeedMaker.Generate

/-! From the logarithm of the input width alone we generate both circuits and all three calibration tables. The seed search fits in the linear part of the budget. -/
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


open Exact.Run

def prepare (r : Settings) (A C j p : ℕ) : Charged (Bootstrap.Pair (side C p)) :=
  let v := r.make (Settings.seedLog C p)
  let t := runTables A C j p v.out
  ⟨t.out,v.cost + t.cost⟩

theorem prepared (r : Settings) :
    ∃ A C j K N : ℕ, ∀ p ≥ N,
      let t := prepare r A C j p
      t.cost ≤ K * quasi 18 (2^p) ∧ t.out.circuits.Valid C ∧
        Recenter.Verified C j p t.out.circuits t.out.output := by
  obtain ⟨A,C,j,K,N,hc,ht⟩ := from_product r.budget
  refine ⟨A,C,j,K+1,N+r.cutoff C,fun p hp => ?_⟩
  obtain ⟨hv,he⟩ := r.at_side hc (p:=p) (by omega)
  obtain ⟨hb,hl,_,hu⟩ := ht p (by omega) _ hv
  have hq : 2^p ≤ quasi 18 (2^p) := Nat.le_mul_of_pos_right _ (pow_pos (digits_pos (by positivity)) _)
  rw [Nat.succ_mul,add_comm]
  exact ⟨Nat.add_le_add (he.trans hq) hb,hl,hu⟩

theorem seed_tables :
    ∃ (C j K N : ℕ) (g : ∀ p, Charged (Bootstrap.Pair (side C p))), ∀ p ≥ N,
      (g p).cost ≤ K * quasi 18 (2^p) ∧ (g p).out.circuits.Valid C ∧
        Recenter.Verified C j p (g p).out.circuits (g p).out.output := by
  obtain ⟨r⟩ := settings
  obtain ⟨A,C,j,K,N,h⟩ := prepared r
  exact ⟨C,j,K,N,prepare r A C j,h⟩

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
