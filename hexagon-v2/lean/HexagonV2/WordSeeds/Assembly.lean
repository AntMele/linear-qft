import HexagonV2.WordSeeds.Candidates

/-!
# Candidate lists at arbitrary word widths

Each possible dyadic seed is substituted into the overlapping
construction. The final statement bounds all these lists, including
those arising from rejected phase trials.
-/

namespace HexagonV2.WordSeeds
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Twirl
open Bootstrap Calibration
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {w a b c C D F g i j k l m n p q r s t u : ℕ}

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 1000000

namespace Settings

def assemblyFactor (C : ℕ) := (8*(C+9)+2)*165

theorem assembly_size (hs : 0 < s) {v : Listing.Source (side s l)}
    (hv : Bounded v (C*side s l)) :
    Bounded (assemble hs l v) (assemblyFactor C*(s+l)) := by
  let z := (Listing.blocks 4 s (l+1) hs).2
  have hn := side_le hs l
  have h₀ : Listing.volume s (Listing.width 4 s (l+1)) (Listing.blocks 4 s (l+1) hs).1 ≤
      165*(s+l) := by
    have hh := (call_bound z).2
    unfold Listing.volume
    unfold side at hn
    omega
  constructor
  · change side s l + v.workBits ≤ _
    have hw : side s l + v.workBits ≤ (1+C)*side s l := by
      rw [add_mul,one_mul]; exact Nat.add_le_add_left hv.1 _
    refine (hw.trans (Nat.mul_le_mul_left _ hn)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold assemblyFactor; omega)
  · have hg := Listing.emit_bound (G:=C) z v.gates hv.2
    rw [assemblyFactor,mul_assoc]
    exact hg.trans (Nat.mul_le_mul_left _ h₀)

variable (R : Settings)

def candidates (hs : 0 < s) (l : ℕ) : List (Listing.Source s) :=
  (R.trials (side s l) (side s l)).map (assemble hs l)

theorem selected (hs : 0 < s) (l : ℕ) : R.make s l ∈ R.candidates hs l := by
  rw [make,dif_pos hs]
  exact List.mem_map.mpr ⟨_,R.trial_mem _ _,rfl⟩

theorem candidates_count (hs : 0 < s) (l : ℕ) :
    (R.candidates hs l).length ≤ 2^((R.productExponent*320)*(s+l)) := by
  rw [candidates,List.length_map]
  have hu := side_large hs l
  apply (R.trial_count (by omega : 0 < side s l) _).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := side_le hs l; omega)

theorem candidates_size (hs : 0 < s) {v : Listing.Source s} (h : v ∈ R.candidates hs l) :
    Bounded v (assemblyFactor (R.factor*2)*(s+l)) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have hh := R.trial_size (by have := side_large hs l; omega : 0 < side s l) hu
  rw [← two_mul,← mul_assoc] at hh
  exact assembly_size hs hh

end Settings

end HexagonV2.WordSeeds
