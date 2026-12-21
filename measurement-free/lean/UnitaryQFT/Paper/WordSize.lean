import UnitaryQFT.Quantum.Ideal
import UnitaryQFT.Inverse.Normalize

/-!
# Choosing the words for a dyadic transform

For P = 2^p input qubits, choose the least power of two q above or
equal to 256(p+1). Starting at p = 16, P/q is even, so the two layers
have k+1 pairs. The inverse series uses degree j = ⌈P/p⌉.
-/

noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT Matrix

variable {p P q k j : ℕ}

def exponent (p : ℕ) := Nat.clog 2 (256*(p+1))
def wordWidth (p : ℕ) := 2 ^ exponent p
def pairIndex (p : ℕ) := 2 ^ (p-(exponent p+1)) - 1
def cutoff (p : ℕ) := (2^p+p-1)/p

theorem word_range (p : ℕ) :
    256 * Nat.clog 2 (2*2^p) ≤ wordWidth p ∧ wordWidth p ≤ 512 * (p+1) := by
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)]
  have h : 1 < 256*(p+1) := by omega
  have he : 0 < exponent p := Nat.clog_pos (by decide : 1 < 2) h
  have hpred : 2^(exponent p).pred < 256*(p+1) :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _, ?_⟩
  rw [wordWidth, ← Nat.succ_pred_eq_of_pos he, pow_succ]
  omega

theorem word_minimal (p a : ℕ) (ha : 256 * Nat.clog 2 (2*2^p) ≤ 2^a) :
    wordWidth p ≤ 2^a := by
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)] at ha
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha)

theorem word_even (p : ℕ) : wordWidth p / 2 + wordWidth p / 2 = wordWidth p := by
  have he : 0 < exponent p := Nat.clog_pos (by decide : 1 < 2)
    (show 1 < 256*(p+1) by omega)
  rw [wordWidth, ← Nat.succ_pred_eq_of_pos he, pow_succ]
  omega

theorem room (hp : 16 ≤ p) : 1024 * (p+1) ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ]; omega

theorem pack_size (hp : 16 ≤ p) :
    wordWidth p * (2 * (pairIndex p + 1)) = 2^p := by
  have h : 2 ^ (exponent p + 1) ≤ 2^p := by
    rw [pow_succ]
    change wordWidth p * 2 ≤ 2^p
    have := (word_range p).2
    have := room hp
    omega
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  rw [pairIndex, Nat.sub_add_cancel (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)), wordWidth, ← mul_assoc, ← pow_succ,
    ← pow_add, Nat.add_sub_of_le he]

/-- The selected cutoff is the least degree with pj ≥ P. -/
theorem cutoff_spec (hp : 0 < p) :
    2^p ≤ p*cutoff p ∧ p*cutoff p < 2^p+p ∧ ∀ j, 2^p ≤ p*j → cutoff p ≤ j := by
  have hpow : 0 < (2:ℕ)^p := by positivity
  have hmod := Nat.mod_lt (2^p+p-1) hp
  have he := Nat.div_add_mod (2^p+p-1) p
  unfold cutoff
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  rw [Nat.div_le_iff_le_mul hp, mul_comm j p]
  omega

/-- All arithmetic hypotheses of the word and normalization lemmas. -/
theorem parameters (hp : 16 ≤ p) :
    let P := 2^p
    let q := wordWidth p
    let k := pairIndex p
    let j := cutoff p
    0 < q ∧ q/2+q/2 = q ∧ q*(2*(k+1)) = P ∧ 64 ≤ P ∧ q ≤ P ∧ k ≤ P ∧
    256 * Nat.clog 2 (2*P) ≤ q ∧ q ≤ 512*(p+1) ∧ P ≤ p*j ∧ p*j < P+p := by
  have hq : 0 < wordWidth p := by unfold wordWidth; positivity
  have hs := pack_size hp
  have hl := room hp
  have hn := cutoff_spec (by omega : 0 < p)
  refine ⟨hq, word_even p, hs, by omega, ?_, ?_, (word_range p).1, (word_range p).2,
    hn.1, hn.2.1⟩
  · rw [← hs]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [← hs]
    exact le_trans (by omega : pairIndex p ≤ 2*(pairIndex p+1)) (Nat.le_mul_of_pos_left _ hq)

theorem exponential (hP : 64 ≤ P) :
    40 * Real.sqrt (2 / 2^P) ≤ 1 / (2:ℝ)^(P/4) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
  calc
    _ ≤ (2:ℝ)^12 * 2^(P/4*2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Transport along an equality of register widths changes no amplitudes. -/
def channel (h : q*(2*(k+1)) = P) : Process (Word P) (Word P) :=
  h ▸ Taylor.idealChannel q k

theorem channel_accuracy (h : q*(2*(k+1)) = P) (hP : 64 ≤ P)
    (even : q/2 + q/2 = q) (hq : 0 < q) (width : 256 * Nat.clog 2 (2*P) ≤ q) :
    (channel h).TP ∧
    Process.diamond (channel h) (fourierChannel P) ≤ 1 / (2:ℝ)^(P/4) := by
  subst P
  obtain ⟨ht, he⟩ := Taylor.ideal_accuracy (k := k) even hq width
  exact ⟨ht, he.trans (exponential hP)⟩

/-- For every dyadic width P ≥ 65536, the concrete ideal process has
diamond error at most 2^(-⌊P/4⌋). No gate synthesis is assumed here. -/
theorem ideal_accuracy (hp : 16 ≤ p) :
    (channel (pack_size hp)).TP ∧
    Process.diamond (channel (pack_size hp)) (fourierChannel (2^p)) ≤
      1 / (2:ℝ)^((2^p:ℕ)/4) := by
  obtain ⟨hq,even,_,hP,_,_,width,_⟩ := parameters hp
  exact channel_accuracy (pack_size hp) hP even hq width

/-- The inverse-series estimate at the same width and cutoff. -/
theorem normalized_overlap (hp : 16 ≤ p) :
    let q := wordWidth p
    let k := pairIndex p
    let j := cutoff p
    ‖Inverse.normalizer q k j‖ ≤ 1 ∧
    ‖Inverse.normalizer q k j *
      (((retainedMatrix (near q (2*(k+1))))ᴴ * comparisonBlock q k).trace /
        (2:ℂ)^(q*(2*(k+1)))) - (63/64:ℂ)‖ ≤ 1 / 2^(2^p:ℕ) := by
  obtain ⟨_, even, _, hP, hq, hk, width, _, hcut, _⟩ := parameters hp
  have h := Inverse.normalize_overlap even rfl hP hq width hk hcut
    (finalWords _ _) (finalWords_gram _ _)
  dsimp only
  rw [← ordered_retained, comparisonBlock, overlap_reindex, alternating_eq, twoLayers_eq]
  exact h

/-- Even allowing one word per term, the cutoff occupies linear space. -/
theorem degree_width (hp : 16 ≤ p) :
    wordWidth p * cutoff p ≤ 1024 * 2^p := by
  have hw := (word_range p).2
  have hroom := room hp
  have hc := (cutoff_spec (by omega : 0 < p)).2.1
  have h := Nat.mul_le_mul_right (cutoff p) (by omega : wordWidth p ≤ 544 * p)
  rw [Nat.mul_assoc] at h
  omega

/-- All arithmetic constraints in the finite-synthesis interface have
explicit witnesses once the width threshold is at least 65536. -/
theorem witnesses {K l : ℕ} (hK : 65536 ≤ K) (fit : K*(l+1) ≤ 2^p) :
    ∃ q k j : ℕ, q*(2*(k+1)) = 2^p ∧ q/2+q/2 = q ∧
      256 * Nat.clog 2 (2*(2^p)) ≤ q ∧ 2^p ≤ p*j ∧
      q = wordWidth p ∧ k = pairIndex p ∧ j = cutoff p ∧
      q ≤ 512*(p+1) ∧ q*j ≤ 1024*2^p := by
  have h : 2^16 ≤ (2:ℕ)^p :=
    le_trans (by omega : 2^16 ≤ K) ((Nat.le_mul_of_pos_right _ (by omega)).trans fit)
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  obtain ⟨_, even, size, _, _, _, width, upper, hc, _⟩ := parameters hp
  exact ⟨_, _, _, size, even, width, hc, rfl, rfl, rfl, upper, degree_width hp⟩

/-- The same result indexed directly by the input width. -/
theorem large_dyadic (power : ∃ p : ℕ, P = 2^p) (large : 65536 ≤ P) :
    ∃ q k : ℕ, ∃ h : q*(2*(k+1)) = P,
      256 * Nat.clog 2 (2*P) ≤ q ∧ q ≤ 512 * Nat.clog 2 (2*P) ∧
      (channel h).TP ∧ Process.diamond (channel h) (fourierChannel P) ≤ 1 / (2:ℝ)^(P/4) := by
  obtain ⟨p,rfl⟩ := power
  have hp : 16 ≤ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp large
  refine ⟨_, _, pack_size hp, (word_range _).1, ?_, ideal_accuracy hp⟩
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)]
  exact (word_range _).2

section Joint
open Taylor
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000

/-- The ideal comparison and correction circuit also approximates the
joint state, including every work register, on the initialized subspace. -/
theorem ideal_joint (hp : 16 ≤ p) :
    let q := wordWidth p
    let k := pairIndex p
    let r := 2*(k+1)
    let T := residualTests q r
    let d := order q r
    let U := T.units (near q r) (comparisonUnitary q k) d
    let J := T.start d (0 : Flags q k)
    let K := appendWork J (uniformShifts (q*r))
    let L := withPhaseRegister K (2^(q*r))
    let W := calibrated K (multiplex U) (2^(q*r)) (wordScale q k)
    IsIso L ∧ IsIso W ∧ ‖W * L - L * qft (q*r)‖ ≤ 1 / (2:ℝ)^((2^p:ℕ)/4) := by
  obtain ⟨hq, even, size, large, _, _, width, _⟩ := parameters hp
  let q := wordWidth p
  let k := pairIndex p
  let r := 2*(k+1)
  let T := residualTests q r
  let d := order q r
  let U := T.units (near q r) (comparisonUnitary q k) d
  let J := T.start d (0 : Flags q k)
  have heq : q*r = 2^p := size
  have hw : 256 * Nat.clog 2 (2*(q*r)) ≤ q := by rw [heq]; exact width
  have hP : 0 < q*r := by rw [heq]; positivity
  have hu := comparison_iso q k
  have hj : IsIso J :=
    (T.atShift (0,0)).embedding_iso d _ (residual_budget hP hw even)
  have hm : IsIso (multiplex U) :=
    multiplex_iso fun i => (T.atShift i).oracle_iso d (sandwich_iso (near q r) hu i)
  have he := averaged_error even hP hw hu (0 : Flags q k)
  have hi := (ideal_comparisons q k even).2.1
  rw [init_block, hi, smul_smul] at he
  have ht : 72/100 ≤ ‖wordScale q k‖ :=
    (ideal_word_scalar (k := k) even hq rfl hw).2.2.2
  obtain ⟨hl, hm', herr⟩ := calibration (m := q*r) (t := wordScale q k)
    (appendWork_iso hj (shifts_len _)) hm (qft_iso _) he ht (by rw [wordScale, sub_self, norm_zero]; positivity)
  refine ⟨hl, hm', herr.trans ?_⟩
  rw [heq, show (1:ℝ)/2^(2^p:ℕ)+1/2^(2^p:ℕ) = 2/2^(2^p:ℕ) by ring]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    (exponential large)

end Joint
end UnitaryQFT.Dyadic
