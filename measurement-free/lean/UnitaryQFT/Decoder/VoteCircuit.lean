import UnitaryQFT.Decoder.VoteDirect
import UnitaryQFT.Decoder.Circuit

/-! Explicit bounds for the full-register decoder including protected
checks. There are t = ⌈log₂ ⌈log₂ k⌉⌉ voting rounds. Each round is linear,
as is the encoder, so the resulting decoder costs O(k log log k). -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Subword Seed
open Encoding (Computes write)

variable {k : ℕ}

def decodingBudget (k : ℕ) := (10810000 + 40000 * Nat.clog 2 (Nat.clog 2 k)) * k

theorem protected_direct (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (a : Fin k ↪ Y)
        (enc : Bits k → Y → Bool) (dec : (Y → Bool) → Bits k),
      Fintype.card Y ≤ 4*k ∧ Computes enc (1620*k) ∧ Computes dec (decodingBudget k) ∧
      (∀ x i, enc x (a i) = x i) ∧
      (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
      ∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  let l := Nat.clog 2 k
  let t := Nat.clog 2 l
  have hl : 2 ≤ l := by
    by_contra! h
    have : t = 0 := Nat.clog_of_right_le_one (by omega) _
    change 20 ≤ t at ht
    omega
  have ha : k ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hb : l ≤ 2^t := Nat.le_pow_clog (by decide) _
  have h₁ : 2^(t-1) < l := Nat.pow_pred_clog_lt_self (by decide) hl
  have h₂ : 2^(l-1) < k := Nat.pow_pred_clog_lt_self (by decide) hk
  change 20 ≤ t at ht
  obtain ⟨J,R,fj,dj,fr,dr,hj,hr,H,hH,hD⟩ :=
    direct_checks (t:=t) (by omega) (by omega : 0 < k)
      (ha.trans (Nat.pow_le_pow_right (by decide) hb))
  have hs := terminal_size ht hb
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans h₂.le) hj.le
  obtain ⟨Y,fy,dy,hY,C,hC,hc⟩ := recursive_code H hH (by rw [hj]; positivity) hr
    (by omega) ha hs k (Fin k) (Fintype.card_fin _)
  have hy : Fintype.card Y ≤ 4*k := by omega
  obtain ⟨e,d,rfl,rfl,he,hd,hf⟩ := C.common hk hy
  refine ⟨Y,fy,dy,C.data,_,_,hy,hC.mono (by omega),(hc _ hD).mono ?_,he,hd,hf⟩
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _)
  unfold decodingBudget t l
  ring_nf
  exact le_rfl

theorem physical_direct (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Fin k ↪ I)
      (enc : Bits k → I → Bool) (dec : (I → Bool) → Bits k),
      Fintype.card I ≤ 4*k ∧
      Alphabet (move (write enc)) (14616*k) (1624*k) ∧
      Alphabet (move (write dec)) (9*(k+decodingBudget k)) (k+decodingBudget k) ∧
      (∀ x i, enc x (a i) = x i) ∧
      (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
      ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  obtain ⟨I,fi,di,a,enc,dec,hi,hc,hd,hs,hl,hf⟩ := protected_direct hk ht
  exact ⟨I,fi,di,a,enc,dec,hi,(write_cost hc).mono (by omega) (by omega),
    by simpa only [Fintype.card_fin] using write_cost hd,hs,hl,hf⟩

theorem estimates_cost (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (a : Fin k ↪ Y)
        (R : Y → Row k) (D : (Y → Bool) → Bits k),
      Fintype.card Y ≤ 4*k ∧ Computes (encodeRows R) (1620*k) ∧
      Computes D (decodingBudget k) ∧
      (∀ x i, encodeRows R x (a i) = x i) ∧
      (∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (fun e => recover (encodeRows R) D
          (syndrome a (encodeRows R) e) ≠ e) ≤ 1/(k:ℝ)^5) ∧
      ∀ p w : ℕ, ∀ hw : 28 ≤ w, ∀ t : Fin k → Word p,
        (independent (fun i => estimateLaw (show 0 < w by omega) ((R i).lift t))).prob
          (fun e => scan R D (received R t e) p ≠ t) ≤ (p:ℝ)/(k:ℝ)^5 := by
  obtain ⟨Y,fy,dy,a,enc,D,hy,hc,hd,hs,hl,hf⟩ := protected_direct hk ht
  obtain ⟨R,rfl⟩ := as_rows enc hl
  refine ⟨Y,fy,dy,a,R,D,hy,hc,hd,hs,?_,fun _ _ hw t => scan_failure hw t R D hf⟩
  intro P hp
  refine (Law.prob_mono _ ?_).trans (hf P hp)
  exact fun e h => of_not_not fun he => h (recover_error a _ D e he)

end UnitaryQFT.Voting
