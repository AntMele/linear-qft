import HexagonV2.WordSeeds.Output

/-!
# Selecting the constants and the working width

The settings are fixed independently of the Fourier width and the
requested precision. They contain no circuit advice. The product seed
uses a dyadic width large enough for both the operands and the error.
The reader always asks for four bits of precision.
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

structure Settings where
  phase : SeedMaker.Settings
  reader : ℕ
  ok : Listing.ShortGenerator (Bootstrap.small reader) 4 reader

theorem settings : Nonempty Settings := by
  obtain ⟨r⟩ := SeedMaker.settings
  obtain ⟨C,hC⟩ := Bootstrap.generator
  exact ⟨⟨r,C,hC⟩⟩

namespace Settings

variable (R : Settings)

def logWidth (s l : ℕ) := max R.phase.start (Nat.clog 2 (s+2*l+10))

def width (s l : ℕ) := 2^R.logWidth s l

def padding := 2^R.phase.start+48

def readerFactor := 1+5*Listing.budget 4 R.reader

def factor := costFactor R.phase.budget R.readerFactor * R.padding

theorem start (s l : ℕ) : R.phase.start ≤ R.logWidth s l := le_max_left ..

theorem lower (s l : ℕ) : s+2*l+10 ≤ R.width s l :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))

theorem upper (hs : 0 < s) (l : ℕ) : R.width s l ≤ R.padding*(s+l) := by
  have hc : 2^Nat.clog 2 (s+2*l+10) ≤ 4*(s+2*l+10) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.clog_mono_right 2 (show s+2*l+10 ≤ 2*(s+2*l+10) by omega))).trans
      (exp_dyadic (by omega))
  have hp := Nat.le_mul_of_pos_right (2^R.phase.start) (by omega : 0 < s+l)
  rw [padding,add_mul,width,logWidth]
  rcases le_total R.phase.start (Nat.clog 2 (s+2*l+10)) with h|h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

def productList (s l : ℕ) := (R.phase.make (R.logWidth s l)).out

def reading (s : ℕ) := (Bootstrap.make R.reader s).out

theorem fit_product (s l : ℕ) : (R.productList s l).Fits (R.width s l) R.phase.budget :=
  (R.phase.good (R.start s l)).1

theorem fit_reader (hs : 0 < s) : Bootstrap.Fits R.readerFactor (R.reading s) :=
  Bootstrap.make_spec R.ok hs

/-- This direct version uses even s so that 2^(-s/2) is dyadic. -/
def direct (s l : ℕ) : Listing.Source s :=
  asList (wordCircuit (R.productList s l) (R.reading s) (R.width s l))

theorem direct_correct (hs : 3 ≤ s) (he : 2 ∣ s) (l : ℕ) :
    Certified (R.direct s l) (R.factor*(s+l)) l := by
  have hh := R.lower s l
  have hc := word_correct (R.fit_product s l) (R.fit_reader (by omega : 0 < s))
    hs he (by omega) (by omega : 2*l+10 ≤ R.width s l)
  exact hc.mono ((Nat.mul_le_mul_left _ (R.upper (by omega) l)).trans_eq (mul_assoc ..).symm)

def short (s : ℕ) : Listing.Source s := R.direct s s

theorem short_ok : Listing.ShortGenerator R.short 4 (R.factor*2) := by
  rintro s k ⟨p,hp⟩ hk
  have hs : 3 ≤ s := by omega
  have he : 2 ∣ s := by
    cases p with
    | zero => simp at hp; omega
    | succ p => rw [hp,pow_succ]; exact dvd_mul_left _ _
  exact (R.direct_correct hs he s).spec (by rw [mul_assoc,two_mul]) (by omega)

end Settings

end HexagonV2.WordSeeds
