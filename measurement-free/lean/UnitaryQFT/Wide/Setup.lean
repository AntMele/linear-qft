import UnitaryQFT.Wide.Width

/-! One set of parameters works for every pair of pieces. In particular, all layers use the same subword generator and the same compaction network. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}

open Filter Outer
variable {u : Correction.Settings}

abbrev Input (p : ℕ) := Pairs (count p) (width p)

def routingFactor (u : Correction.Settings) :=
  Routing.factor u.machine (degree u.outer.C) (degree u.outer.C)
def common (u : Correction.Settings) := u.divisor + 4
def unitCost (u : Correction.Settings) := u.factor + routingFactor u + 98

structure Ready (u : Correction.Settings) (p : ℕ) : Prop where
  start : u.start ≤ p
  width_ok : Width u.outer.C p
  margin : Routing.Margin p
  fits : Routing.Fits u.machine (degree u.outer.C) (count p) p (chunk u.outer.C p) (chunk u.outer.C p)
  error : (blocks u.outer.C:ℝ) * (blocks u.outer.C * Correction.tol (common u) p) ≤
    Correction.tol (2*common u) p

theorem ready (u : Correction.Settings) : ∀ᶠ p in atTop, Ready u p := by
  let C := u.outer.C
  let n := blocks C
  have hh : 0 < common u := by unfold common;omega
  filter_upwards [widths C,Routing.available u.machine (degree_pos C),
    Correction.absorb (common u) (n*n) 0 hh,eventually_ge_atTop u.start] with p hw hf he hp
  refine ⟨hp,hw,hf.1,hf.2 hw.small (count_le hw.large) hw.rows,?_⟩
  have hn : (n:ℝ)*n ≤ (2:ℝ)^(n*n) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=n*n)).le
  rw [pow_zero,mul_one] at he
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Correction.pos _ _).le).trans he

theorem Width.pack {C : ℕ} (f : Width C p) :
    count p*side C p ≤ 2^p := by
  rw [←Outer.packed f.large,mul_comm (Dyadic.wordWidth _)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by have := word_bound p;omega) f.divides)

def direct (f : Ready u p) :
    Net (Batch.ideal (I:=Fin (count p)) (s:=side u.outer.C p))
      (Correction.tol u.divisor p) (u.factor*2^p) :=
  ⟨u.run p f.start,(u.verified f.start).2,(u.verified f.start).1⟩

def correction (f : Ready u p) (i j : ℕ)
    (ha : side u.outer.C p < places (width p) (chunk u.outer.C p) i j) :
    Net (Routing.target (m:=count p) (s:=chunk u.outer.C p) (t:=chunk u.outer.C p)
      (excess (width p) (chunk u.outer.C p) i j))
      (Correction.tol 4 p) (routingFactor u*2^p) := by
  rw [f.width_ok.halves] at ha
  have hb : 2 ≤ chunk u.outer.C p/2 := by have := f.width_ok.many;omega
  let q := f.width_ok.ready ha
  exact ⟨Routing.build f.fits q le_rfl hb,
    (Routing.verified f.fits q le_rfl hb f.margin).2,
    (Routing.verified f.fits q le_rfl hb f.margin).1⟩

end Wide

end UnitaryQFT.Preprocessing.Wired
