import HexagonV2.WordSeeds.Calibration
import HexagonV2.WordSeeds.Reader
import HexagonV2.WordSeeds.Assembly

/-!
# Combining the classical charges

These bounds use the bit accounting of the seed search, calibration,
and overlapping list assembly. They concern the one-word ingredient.
The word circuit itself is an executable composition of fixed templates.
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

theorem scale_charge {x : ℕ} (h : x ≤ 2^(a*u)) (hu : u ≤ b*t) :
    x ≤ 2^((a*b)*t) := by
  rw [mul_assoc]
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hu))

theorem write_charge {v : Listing.Source s} (ht : 0 < t) (hs : s ≤ t)
    (h : Bounded v (C*t)) :
    Listing.serialize v.gates ≤ 2^((5*C+2)*t) := by
  have hd : digits (s+v.workBits) ≤ (C+1)*t := by
    refine (digits_le _).trans ?_
    rw [add_mul,one_mul]
    have := h.1
    omega
  have hg : 1+4*v.gates.length ≤ (4*C+1)*t := by
    rw [add_mul,one_mul,mul_assoc]
    have := h.2
    omega
  have hh := Listing.serialize_bound v.gates hd (Nat.mul_pos (Nat.succ_pos C) ht)
  apply hh.trans
  apply (Nat.mul_le_mul (hg.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

private theorem translation_charge (hs : 0 < s) (l T : ℕ) :
    T*(s*digits s + (l+1)*digits (l+1)) ≤ 2^((T+3)*(s+l)) := by
  let N := s+l
  have hn : 0 < N := by unfold N; omega
  have h (x : ℕ) (hx : x ≤ N) : x*digits x ≤ 2^(2*N) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (hx.trans Nat.lt_two_pow_self.le)
      (((digits_le _).trans hx).trans Nat.lt_two_pow_self.le)
  have he := Nat.add_le_add (h s (by unfold N; omega)) (h (l+1) (by unfold N; omega))
  have hh := (Nat.le_mul_of_pos_right T hn).trans Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul hh he).trans
  rw [← mul_two,← pow_succ,← pow_add,add_mul]
  change 2^(T*N+(2*N+1)) ≤ 2^(T*N+3*N)
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Settings

variable (R : Settings)

/-- The three selection costs, plus writing the resulting numbered
word circuit once. These are the charges of the underlying routines.
No exhaustive scan of the final gate alphabet is performed. -/
def directCharge (s l : ℕ) :=
  (R.phase.make (R.logWidth s l)).cost +
  (Bootstrap.make R.reader s).cost +
  (calibration (R.reading s) (R.width s l)).cost +
  Listing.serialize (R.direct s l).gates

theorem direct_charge :
    ∃ B : ℕ, ∀ s l : ℕ, 0 < s → R.directCharge s l ≤ 2^(B*(s+l)) := by
  obtain ⟨L,hL⟩ := R.reader_charge
  refine ⟨?B,?_⟩
  swap
  intro s l hs
  have hn : 0 < s+l := by omega
  have hp := scale_charge (R.phase.good (R.start s l)).2 (R.upper hs l)
  have hr := scale_charge (hL s hs) (show s ≤ 1*(s+l) by omega)
  have hc := scale_charge (calibration_bound (R.fit_reader hs) hs
    (by have := R.lower s l; omega : s ≤ R.width s l)) (R.upper hs l)
  have hw := write_charge hn (Nat.le_add_right s l) (R.trial_size hs (R.trial_mem s l))
  exact pair_charge hn (pair_charge hn (pair_charge hn hp hr) hc) hw

/-- Assembly uses the chosen short circuit once as the source for
the repeated blocks, and includes the ordinary and controlled streams. -/
def charge (hs : 0 < s) (l : ℕ) :=
  R.directCharge (side s l) (side s l) + Listing.overhead R.short 4 s (l+1) hs

theorem charge_bound : ∃ B : ℕ, ∀ s l : ℕ, ∀ hs : 0 < s, R.charge hs l ≤ 2^(B*(s+l)) := by
  obtain ⟨A,hA⟩ := R.direct_charge
  obtain ⟨T,hT⟩ := R.short_ok.outer (by decide)
  refine ⟨A*320+(T+3)+1,fun s l hs => ?_⟩
  have ht := side_large hs l
  have hd := hA (side s l) (side s l) (by omega)
  exact pair_charge (by omega) (scale_charge hd (by have := side_le hs l; omega))
    ((hT s hs (l+1) (by omega)).trans (translation_charge hs l T))

end Settings

end HexagonV2.WordSeeds
