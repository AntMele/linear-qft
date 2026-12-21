import UnitaryQFT.SeedMaker.Accept
import UnitaryQFT.Bootstrap.Count

/-! Simulate each trial on the input basis, collect its coefficients and evaluate the mean at a rounded root. We bound all three costs at the precision used by the test. -/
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

open Calibration.Small Exact.Run

def probe (s : ℕ) (gs : List (Gate n)) : Charged Bool :=
  let v := Seed.first s gs
  let c := tab gs.length v.out
  let d := gs.length+2*s
  let m := accuracy s
  let t := guardBits s
  let b := longWidth s d t m
  let z := root s t
  let h := pass b c.out z.out (Root.bits s t+1) 0 (2^s)
  ⟨enough h.out (Calibration.shift s t d) m,v.cost + (c.cost + (z.cost + (h.cost + trial b)))⟩

theorem probe_out (gs : List (Gate n)) :
    (probe s gs).out = passesSeed s gs := by
  simp only [probe,passesSeed,Seed.first_out,tab_out,evaluate,pass_eq,root_eq]

def cell (s g : ℕ) := unitWidth s (g+2*s) (guardBits s) (accuracy s)

theorem cell_bounds (s g : ℕ) : Calibration.width s g ≤ cell s g ∧ 1 ≤ cell s g ∧
    cell s g ≤ g+128*(s+1) := by
  unfold cell unitWidth Calibration.width Root.bits guardBits accuracy
  omega

theorem probe_cost (gs : List (Gate n)) :
    (probe s gs).cost ≤ Seed.tabulationCost s gs + 16384*(2^s)^3*(cell s gs.length)^4 := by
  let t := guardBits s
  let L := cell s gs.length
  let Q : ℕ := 2^s
  obtain ⟨hc,hl,_⟩ := cell_bounds s gs.length
  have hq : 1 ≤ Q := Nat.one_le_pow _ _ (by decide : 0 < 2)
  have hh : 1 ≤ L := hl
  have h₀ : (root s t).cost ≤ 512*L^4 := by
    refine (root_bound s t).trans ?_
    have ht : Root.bits s t + 4 ≤ L := by unfold L cell unitWidth t;omega
    have hu : s+1 ≤ L := by unfold L cell unitWidth; omega
    calc
      _ ≤ L*L*(512*L^2) := by gcongr
      _ = _ := by ring
  have h₁ : price s gs.length ≤ Q^3*(2048*L^4) := by
    exact (price_bound _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right hl (by decide)))))
  have h₂ : (12*Q+1)*trial (L*Q) + trial (L*Q) ≤ 7168*Q^3*L^4 := by
    rw [←Nat.succ_mul]
    have hb := trial_bound (L*Q) (Nat.mul_pos hh hq)
    calc
      _ ≤ (14*Q)*(512*(L*Q)^2) := Nat.mul_le_mul (by omega) hb
      _ = 7168*Q^3*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide))
  simp only [probe,Seed.first_cost,tab_cost,pass_cost]
  apply Nat.add_le_add_left
  apply (Nat.add_le_add h₁ (Nat.add_le_add h₀ h₂)).trans
  have he := Nat.le_mul_of_pos_left (512*L^4) (by positivity : 0 < Q^3)
  change _ ≤ 16384*Q^3*L^4
  ring_nf at he ⊢
  omega

theorem single (gs : List (Gate n)) (hs : 1 ≤ s) (hn : 2*s ≤ n) (hw : n ≤ C*s)
    (hg : gs.length ≤ C*s) : (probe s gs).cost ≤ 2^(32*widthBound C s) := by
  let B := widthBound C s
  have hb : B = C*s+300*s := by unfold B widthBound;ring
  have h₀ : Seed.tabulationCost s gs ≤ 2^(31*B) := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ n by omega)
    apply ((Nat.mul_le_mul_right (Seed.work gs) (Nat.mul_le_mul ht ht)).trans
      (Seed.table_exp gs hs hw hg)).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul,mul_assoc]
    omega
  have h₁ : 16384*(2^s)^3*(cell s gs.length)^4 ≤ 2^(31*B) := by
    have hc : cell s gs.length ≤ 2^B :=
      le_trans (by have := (cell_bounds s gs.length).2.2;omega : cell s gs.length ≤ B)
        Nat.lt_two_pow_self.le
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)).trans
    rw [show (16384:ℕ) = 2^14 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (probe_cost gs).trans
  apply (Nat.add_le_add h₀ h₁).trans
  rw [←mul_two,←pow_succ]
  change 2^(31*B+1) ≤ 2^(32*B)
  exact Nat.pow_le_pow_right (by decide) (by omega)

end SeedMaker

end UnitaryQFT.Preprocessing.Wired
