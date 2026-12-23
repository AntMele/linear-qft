import HexagonV2.WordSeeds.Settings

/-!
# A generated Fourier test at every positive word size

The overlapping construction delegates a single dyadic transform
to the calibrated circuit. This avoids separate cases for odd words
and for widths one and two.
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

variable (R : Settings)

def gateFactor := 2*Listing.budget 4 (R.factor*2)

def side (s l : ℕ) := 2*Listing.width 4 s (l+1)

theorem side_le (hs : 0 < s) (l : ℕ) : side s l ≤ 160*(s+l) := by
  obtain ⟨_,_,_,ha⟩ := Listing.scale (by decide : 0 < 4) hs (l+1)
  have := (bit_range hs (l+1)).2
  unfold side
  omega

theorem side_even (s l : ℕ) : 2 ∣ side s l := dvd_mul_right _ _

theorem side_large (hs : 0 < s) (l : ℕ) : 3 ≤ side s l := by
  obtain ⟨_,ha,_,_⟩ := Listing.scale (by decide : 0 < 4) hs (l+1)
  unfold side
  omega

def assemble (hs : 0 < s) (l : ℕ) (v : Listing.Source (side s l)) : Listing.Source s :=
  let u := Listing.produce (Listing.blocks 4 s (l+1) hs).2 v
  ⟨u.workBits,u.plain⟩

/-- Only the integer size and the requested number of bits vary. -/
def make (s l : ℕ) : Listing.Source s :=
  if hs : 0 < s then assemble hs l (R.short (side s l)) else ⟨0,[]⟩

theorem correct (hs : 0 < s) (l : ℕ) : Certified (R.make s l) (R.gateFactor*(s+l)) l := by
  have he : 1/(2:ℝ)^(l+1) ≤ 1/2^l :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hw,hg,_,hm,_⟩ := R.short_ok.valid (by decide) hs he
  have hb : bits s (l+1) ≤ 2*(s+l) := (bit_range hs (l+1)).2.trans (by omega)
  rw [make,dif_pos hs,gateFactor,mul_comm 2 (Listing.budget _ _),mul_assoc]
  exact ⟨(Nat.le_succ _).trans (hw.trans (Nat.mul_le_mul_left _ hb)),
    hg.trans (Nat.mul_le_mul_left _ (by omega)),hm.joint⟩

end Settings

/-- This has the joint guarantee of the individual Fourier tests,
with a fixed algorithm selecting the numbered gates. -/
theorem word_tests :
    ∃ (R : Settings) (C : ℕ), ∀ s l : ℕ, 0 < s →
    let v := R.make s l
    v.workBits ≤ C*(s+l) ∧ v.gates.length ≤ C*(s+l) ∧ Scheduled v.gates (C*(s+l)) ∧
    Near (Checks.wordUnit v.gates * init (Word s) (0 : Word v.workBits))
      (init (Word s) (0 : Word v.workBits) * qft s) (1/(2:ℝ)^l/2) := by
  obtain ⟨R⟩ := settings
  refine ⟨R,R.gateFactor,fun s l hs => ?_⟩
  have h := R.correct hs l
  exact ⟨h.width,h.gates,h.depth,h.near⟩

end HexagonV2.WordSeeds
