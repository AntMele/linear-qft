import UnitaryQFT.Bootstrap.Select

/-! Simulate the circuit, evaluate the trace polynomial at the rounded root, and compare two signed integers. Only the real coordinate enters the comparison. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Small Exact.Run
variable {s w C : ℕ}

def probe (s w : ℕ) (gs : List (Gate (s+w))) : Charged Bool :=
  let v := Fourier.coefficients (s:=s) (w:=w) (a:=0) gs
  let d := Fourier.exponent s gs.length
  let m := tests s
  let t := Fourier.guard s m
  let b := longWidth s d t m
  let z := root s t
  let h := pass b v.out z.out (Root.bits s t+1) 0 (2^s)
  ⟨enough h.out (shift s t d) m,v.cost + (z.cost + (h.cost + trial b))⟩

theorem probe_out (gs : List (Gate (s+w))) :
    (probe s w gs).out = passes s w gs := by
  simp only [probe,passes,evaluate,pass_eq,root_eq]

def cell (s g : ℕ) := unitWidth s (Fourier.exponent s g) (Fourier.guard s (tests s)) (tests s)

theorem cell_bounds (s g : ℕ) : Calibration.width s g ≤ cell s g ∧ 1 ≤ cell s g ∧
    cell s g ≤ g+128*(s+1) := by
  unfold cell unitWidth Calibration.width Root.bits tests Fourier.guard Fourier.exponent
  omega

theorem probe_cost (gs : List (Gate (s+w))) :
    (probe s w gs).cost ≤ Seed.tabulationCost s gs + 16384*(2^s)^3*(cell s gs.length)^4 := by
  let t := Fourier.guard s (tests s)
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
  simp only [probe,Fourier.count,pass_cost,add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.add_le_add h₁ (Nat.add_le_add h₀ h₂)).trans
  have he := Nat.le_mul_of_pos_left (512*L^4) (by positivity : 0 < Q^3)
  change _ ≤ 16384*Q^3*L^4
  ring_nf at he ⊢
  omega

end UnitaryQFT.Preprocessing.Bootstrap
