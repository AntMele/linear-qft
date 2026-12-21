import UnitaryQFT.Synthesis.LabelErase
import UnitaryQFT.Decoder.Estimates

/-! A circuit that implements the estimator in Appendix I need only
approximate the probability of a decoding error to constant accuracy.
The error estimate for the ideal distribution is proved separately. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit Finset Twirl Dyadic Subword Seed
open scoped Matrix.Norms.L2Operator

variable {p k q b w g N : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

theorem many_pairs (hp : 256 ≤ p) : p ≤ pairIndex p + 1 := by
  have large (n : ℕ) (hn : 32 ≤ n) : 1024*(n+1)*n ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  have hq : 0 < wordWidth p := by unfold wordWidth; positivity
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2 * wordWidth p)
  calc
    _ ≤ 1024*(p+1)*p := Nat.mul_le_mul_right _ (by have := (word_range p).2; omega)
    _ ≤ 2^p := large p (by omega)
    _ = _ := by rw [← pack_size (by omega : 16 ≤ p)]; ring

theorem readout_error (hp : 256 ≤ p) :
    (wordWidth p : ℝ) / ((pairIndex p + 1 : ℕ) : ℝ)^5 ≤ 1/409600 := by
  have h := many_pairs hp
  have hq : wordWidth p ≤ 1024*(pairIndex p+1) := by have := (word_range p).2; omega
  have hu : 1024*409600 ≤ (pairIndex p+1)^4 :=
    le_trans (by decide : 1024*409600 ≤ 256^4)
      (Nat.pow_le_pow_left (hp.trans h) _)
  have he : wordWidth p * 409600 ≤ (pairIndex p+1)^5 := by
    calc
      _ ≤ 1024*(pairIndex p+1)*409600 := Nat.mul_le_mul_right _ hq
      _ = 1024*409600*(pairIndex p+1) := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hu
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast he

def scanError (R : Y → Row k) (D : (Y → Bool) → Bits k)
    (hw : 28 ≤ w) (t : Words q k) :=
  (independent (fun i => estimateLaw (show 0 < w by omega) ((R i).lift t))).prob
    (fun e => scan R D (received R t e) q ≠ t)

/-- The Fourier states of the original labels survive the estimation.
The estimated labels occupy specified output wires in B. -/
def ReadoutCircuit (R : Y → Row k) (D : (Y → Bool) → Bits k)
    (hw : 28 ≤ w) (q b : ℕ) : Prop :=
  ∃ (B : Type) (_ : Reg B) (_ : Fintype B) (_ : DecidableEq B)
    (U : Sq (Words q k × B)) (f : B → Words q k) (v : Words q k → Ket B),
    width B ≤ b ∧ Gates 3 U b b ∧ Projection f ∧
      Keeps (copies k (qft q)) U v ∧
      ∀ t, |(1-hit v f t) - scanError R D hw t| ≤ 1/409600

def Common (R : Y → Row k) (D : (Y → Bool) → Bits k) :=
  ∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
    (independent P).prob (commonFailure (encodeRows R) D) ≤ 1/(k:ℝ)^5

theorem readout_erases (hp : 256 ≤ p) (R : Y → Row (pairIndex p+1))
    (D : (Y → Bool) → Bits (pairIndex p+1)) (hw : 28 ≤ w)
    (hd : Common R D) (hc : ReadoutCircuit R D hw (wordWidth p) (b*2^p)) :
    Erases (wordWidth p) (pairIndex p+1) ((7*b+10)*2^p) := by
  obtain ⟨B,rb,fb,db,U,f,v,hB,hU,hf,hs,he⟩ := hc
  have ha (t : Words (wordWidth p) (pairIndex p+1)) : |1-hit v f t| ≤ 1/204800 := by
    have hu : scanError R D hw t ≤ 1/409600 :=
      (scan_failure hw t R D hd).trans (readout_error hp)
    have hl : 0 ≤ scanError R D hw t := Law.prob_nonneg _ _
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (he t)).1,(abs_le.mp (he t)).2]
  obtain ⟨E,hE,hδ⟩ := erase_label hU hf hs ha
  have hsize : (pairIndex p + 1)*wordWidth p ≤ 2^p := by
    rw [mul_comm,← pack_size (by omega : 16 ≤ p)]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨E,hE.mono (by rw [add_mul (7*b),mul_assoc 7]; omega),hδ⟩

/-- The outstanding part of Appendix I is a circuit for a suitable
choice of code and decoder. Common by itself is proved below. -/
def ReadoutBound (N b : ℕ) :=
  ∀ p : ℕ, N ≤ p →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (R : I → Row (pairIndex p+1)) (D : (I → Bool) → Bits (pairIndex p+1))
      (w : ℕ) (hw : 28 ≤ w),
      Common R D ∧ ReadoutCircuit R D hw (wordWidth p) (b*2^p)

theorem readout_code (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Fin k ↪ I)
      (R : I → Row k) (D : (I → Bool) → Bits k),
      Fintype.card I ≤ 4*k ∧ Encoding.Computes (encodeRows R) (1620*k) ∧
      (∀ x i, encodeRows R x (a i) = x i) ∧ Common R D := by
  obtain ⟨I,fi,di,a,enc,D,hy,hc,hs,hl,hf⟩ := Voting.independent_bits hk ht
  obtain ⟨R,rfl⟩ := Voting.as_rows enc hl
  exact ⟨I,fi,di,a,R,D,hy,hc,hs,hf⟩

theorem ReadoutBound.erasure (h : ReadoutBound N b) :
    LabelErasureBound (N+256) (7*b+10) := by
  intro p hp
  obtain ⟨I,fi,di,R,D,w,hw,hd,hc⟩ := h p (by omega)
  exact readout_erases (by omega) R D hw hd hc

theorem circuit_bounds_of_readout (h : ProductPhaseBound g) (f : ReadoutBound N b) :
    CircuitBounds := circuit_bounds_of_erasure h f.erasure

end UnitaryQFT
