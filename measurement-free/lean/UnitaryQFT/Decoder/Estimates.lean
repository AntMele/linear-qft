import UnitaryQFT.Decoder.Recursive
import UnitaryQFT.Decoder.Rows
import UnitaryQFT.Shifts.SeedScan

/-! The same code suffices for both applications of Appendix F.
The first application decodes errors using only the syndrome. The
second reads the Fourier labels one column at a time. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Seed

variable {k : ℕ} {Y : Type}

def syndrome (a : Fin k ↪ Y) (enc : Bits k → Y → Bool) (e : Y → Bool) : Y → Bool :=
  fun i => enc (e ∘ a) i ^^ e i

def recover (enc : Bits k → Y → Bool) (dec : (Y → Bool) → Bits k)
    (s : Y → Bool) : Y → Bool :=
  fun i => enc (dec s) i ^^ s i

theorem data_zero (a : Fin k ↪ Y) (enc : Bits k → Y → Bool)
    (hs : ∀ x i, enc x (a i) = x i) (e : Y → Bool) (i : Fin k) :
    syndrome a enc e (a i) = false := by
  simp [syndrome,hs]

/-- The data error itself can serve as the message since the event
controls every message at once. -/
theorem recover_error (a : Fin k ↪ Y) (enc : Bits k → Y → Bool)
    (dec : (Y → Bool) → Bits k) (e : Y → Bool) (h : ¬ commonFailure enc dec e) :
    recover enc dec (syndrome a enc e) = e := by
  have he : dec (syndrome a enc e) = e ∘ a := of_not_not fun h' => h ⟨e ∘ a,h'⟩
  funext i
  simp only [recover,he]
  simp [syndrome]

theorem estimates (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (a : Fin k ↪ Y)
        (R : Y → Row k) (D : (Y → Bool) → Bits k),
      Fintype.card Y ≤ 4*k ∧ Encoding.Computes (encodeRows R) (1620*k) ∧
      (∀ x i, encodeRows R x (a i) = x i) ∧
      (∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (fun e => recover (encodeRows R) D
          (syndrome a (encodeRows R) e) ≠ e) ≤ 1/(k:ℝ)^5) ∧
      ∀ p w : ℕ, ∀ hw : 28 ≤ w, ∀ t : Fin k → Word p,
        (independent (fun i => estimateLaw (show 0 < w by omega) ((R i).lift t))).prob
          (fun e => scan R D (received R t e) p ≠ t) ≤ (p:ℝ)/(k:ℝ)^5 := by
  obtain ⟨Y,fy,dy,a,enc,D,hy,hc,hs,hl,hf⟩ := independent_bits hk ht
  obtain ⟨R,rfl⟩ := as_rows enc hl
  refine ⟨Y,fy,dy,a,R,D,hy,hc,hs,?_,fun _ _ hw t => scan_failure hw t R D hf⟩
  intro P hp
  refine (Law.prob_mono _ ?_).trans (hf P hp)
  exact fun e h => of_not_not fun he => h (recover_error a _ D e he)

end UnitaryQFT.Voting
