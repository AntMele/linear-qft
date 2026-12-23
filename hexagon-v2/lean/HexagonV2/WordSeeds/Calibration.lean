import HexagonV2.WordSeeds.Transform

/-!
# Bit charges for choosing the cutoffs

We count the actual table simulation, coefficient collection and
dyadic calibration program. The width of the intermediate integers
before Horner evaluation is linear in the padded precision.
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

private theorem table_charge {gs : List (Gate n)} (hs : 0 < s) (hw : s ≤ n)
    (ht : s ≤ t) (hn : n ≤ D*s) (hg : gs.length ≤ D*s) :
    Seed.tabulationCost s gs ≤ 2^((10*D+200)*t) := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul he he)).trans
    ((Seed.table_exp gs hs hn hg).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) ht)))

private theorem poly_charge (ht : 0 < t) (hs : s ≤ t) (hc : c ≤ 2^25)
    (hl : l ≤ (D+32)*t) (hi : i ≤ 4) :
    c*(2^s)^3*l^i ≤ 2^((10*D+200)*t) := by
  have ha := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_right _ ht))
  have hb := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hs) 3
  have hd := (Nat.pow_le_pow_left (hl.trans Nat.lt_two_pow_self.le) i).trans
    (Nat.pow_le_pow_right (by positivity) hi)
  apply (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  ring_nf
  omega

theorem pair_charge {x y : ℕ} (ht : 0 < t) (hx : x ≤ 2^(a*t)) (hy : y ≤ 2^(b*t)) :
    x+y ≤ 2^((a+b+1)*t) := by
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right t (Nat.le_add_right a b))
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right t (Nat.le_add_left b a))
  apply (Nat.add_le_add (hx.trans h₁) (hy.trans h₂)).trans
  rw [← mul_two,← pow_succ,add_mul _ 1,one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ht _)

private theorem triple_charge {x y z : ℕ} (ht : 0 < t) (hx : x ≤ 2^(a*t))
    (hy : y ≤ 2^(a*t)) (hz : z ≤ 2^(a*t)) :
    x+y+z ≤ 2^((a+2)*t) := by
  apply (Nat.add_le_add (Nat.add_le_add hx hy) hz).trans
  rw [add_mul,pow_add]
  have h₄ : 4 ≤ 2^(2*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*t by omega)
  exact (show 2^(a*t)+2^(a*t)+2^(a*t) ≤ 2^(a*t)*4 by omega).trans
    (Nat.mul_le_mul_left _ h₄)

theorem calibration_bound {v : Listing.Source s} (hv : Bootstrap.Fits D v)
    (hs : 0 < s) (ht : s ≤ t) :
    (calibration v t).cost ≤ 2^((10*D+202)*t) := by
  have h₀ := hs.trans_le ht
  have hh := Calibration.Fourier.bound (s:=s) (w:=v.workBits) (a:=0) v.gates t
  dsimp only at hh
  rw [Calibration.Fourier.count] at hh
  have hg := hv.2.1.trans (Nat.mul_le_mul_left D ht)
  apply hh.trans
  refine triple_charge (a:=10*D+200) h₀ (table_charge hs (by omega) ht hv.1 hv.2.1) ?_ ?_
  · apply (Calibration.price_bound _ _).trans
    rw [← mul_assoc,mul_comm _ (2048:ℕ)]
    apply poly_charge h₀ ht (by decide) _ (by decide)
    rw [Calibration.width,add_mul]
    omega
  · apply poly_charge h₀ ht (by decide) _ (by decide)
    unfold Calibration.Small.unitWidth Calibration.Root.bits Calibration.Fourier.exponent
      Calibration.Fourier.guard
    rw [add_mul]
    omega

end HexagonV2.WordSeeds
