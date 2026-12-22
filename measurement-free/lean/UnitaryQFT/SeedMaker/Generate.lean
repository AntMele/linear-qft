import UnitaryQFT.SeedMaker.Select

/-! The fixed constants determine the padding and the first input size. The search uses no gate list as advice. -/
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

structure Settings where
  scheme : Family
  start : ℕ
  ok : ∀ k ≥ start,
    let t := scheme.padded k
    scheme.Valid (2^k) (2^t) (step scheme.data t) (parts scheme.data t)
      t (orderBits scheme.data t)

theorem settings : Nonempty Settings := by
  obtain ⟨f⟩ := family
  obtain ⟨N,hN⟩ := eventually_atTop.1 f.eventually_valid
  exact ⟨⟨f,N,hN⟩⟩

namespace Settings

variable (r : Settings) {k p : ℕ}

def make (k : ℕ) : Charged ProductList :=
  if h : r.start ≤ k then
    let q := r.ok k h
    ⟨chosen q,scanCost q⟩
  else ⟨⟨0,[]⟩,0⟩

def budget := max r.scheme.budget (exponent r.scheme)

theorem good (hk : r.start ≤ k) :
    (r.make k).out.Fits (2^k) r.budget ∧
    (r.make k).cost ≤ 2^(r.budget * 2^k) := by
  rw [make,dif_pos hk]
  obtain ⟨hl,hu,hg,hv⟩ := chosen_fits (r.ok k hk)
  have he := Nat.mul_le_mul_right (2^k) (show r.scheme.budget ≤ r.budget from le_max_left ..)
  exact ⟨⟨hl,hu.trans he,hg.trans he,hv⟩,(scan_bound (r.ok k hk)).trans
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_right ..)))⟩

def seedLog (C p : ℕ) := Nat.log 2 ((p+1)/divisor (Seed.exponent C))

def cutoff (C : ℕ) := (2^r.start+2)*divisor (Seed.exponent C)

theorem at_side (hc : r.budget ≤ C) (hp : r.cutoff C ≤ p) :
    (r.make (seedLog C p)).out.Fits (side C p) r.budget ∧
    (r.make (seedLog C p)).cost ≤ 2^p := by
  have hd := divisor_pos (Seed.exponent C)
  unfold cutoff at hp
  rw [add_mul] at hp
  have h : 2^r.start ≤ (p+1)/divisor (Seed.exponent C) :=
    (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hk : r.start ≤ seedLog C p :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (ne_of_gt ((pow_pos (by decide : 0 < 2) r.start).trans_le h))).mpr h
  obtain ⟨h₁,h₂⟩ := r.good hk
  exact ⟨h₁,h₂.trans (side_budget hc (p:=p) (by omega)).2⟩

end Settings

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
