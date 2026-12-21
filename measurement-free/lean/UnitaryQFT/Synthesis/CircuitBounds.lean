import UnitaryQFT.Synthesis.GroupCost
import UnitaryQFT.Encoding.ReadoutScan
import UnitaryQFT.Product.Cyclic

/-! The readout cost includes the preparation and removal of every
gradient register and the reversible scan of all bit positions.
The direct implementation visits all positions at every voting scale.
The separate linear bound needs the compressed voting implementation. -/
noncomputable section
namespace UnitaryQFT
open Readout Dyadic Voting

variable {b p a g : ℕ}

theorem Readout.code_erases (hp : 256 ≤ p)
    (h : Code (pairIndex p+1) (b*(pairIndex p+1))) :
    Erases (wordWidth p) (pairIndex p+1) ((131000000+b)*2^p) := by
  obtain ⟨I,fi,di,G,R,D,hi,hg,hr,hc,hd⟩ := h
  have hs := scan_cost hg.1 (hr (wordWidth p)) hd
  obtain ⟨E,hE,hδ⟩ := readout_cost hp hi hg.2 (hr _) hc hs
  refine ⟨E,hE.mono ?_,hδ⟩
  have hq : wordWidth p * (pairIndex p+1) ≤ 2^p := by
    rw [← pack_size (by omega : 16 ≤ p)]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 130000000 * 2^p + wordWidth p * ((680000+b)*(pairIndex p+1)) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by rw [add_mul]; omega)) _
    _ = 130000000 * 2^p + (680000+b)*(wordWidth p*(pairIndex p+1)) := by ring
    _ ≤ 130000000 * 2^p + (680000+b)*2^p :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-- No circuit or decoder hypotheses. The extra logarithmic factor
counts the scales visited by the direct implementation. -/
theorem Readout.direct_erasure (hp : threshold ≤ p) :
    Erases (wordWidth p) (pairIndex p+1)
      ((131000000+(10810000+40000*Nat.clog 2 (Nat.clog 2 (pairIndex p+1))))*2^p) := by
  obtain ⟨h,hk,ht⟩ := large_code hp
  exact code_erases h (concrete_code hk ht)

theorem Readout.linear_erasure (h : LinearGroups b) :
    LabelErasureBound threshold (131000000+(4*b+10000)) := by
  intro p hp
  obtain ⟨hn,hk,ht⟩ := large_code hp
  exact code_erases hn (groups_code h hk ht)

theorem circuit_bounds_of_groups (h : ProductPhaseBound g) (f : LinearGroups b) :
    CircuitBounds := circuit_bounds_of_erasure h (linear_erasure f)

theorem circuit_bounds_of_trials
    (h : ∀ n l : ℕ, a*(l+1) ≤ n → 1 ≤ n → Nonempty (Product.Trial n l (g*n)))
    (f : LinearGroups b) : CircuitBounds :=
  circuit_bounds_of_groups (Product.cyclic_suffices h) f

end UnitaryQFT
