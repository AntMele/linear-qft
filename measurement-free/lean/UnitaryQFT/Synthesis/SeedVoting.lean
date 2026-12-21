import UnitaryQFT.Shifts.SeedPadding
import UnitaryQFT.Synthesis.LinearReadout
import UnitaryQFT.Encoding.SeedCandidate

/-! The voting code can supply the encoder and decoder in the mask
circuit. Adding a systematic copy makes the data positions explicit.
The decoder ignores these extra positions. -/
noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT LinearQFT.Circuit Finset Subword Readout Readout.Lift
open Voting Voting.Grid Matrix
open Encoding (Computes write)
open scoped Classical

theorem voting_matrix :
    ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → 20 ≤ Nat.clog 2 (Nat.clog 2 k) →
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (G : Matrix R (Fin k) ℤ)
      (D : (R → Bool) → Bits k),
      Fintype.card R ≤ 4*k ∧ Batch.Both G (336*k) ∧ Computes D (b*k) ∧
      ∀ P : R → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure (encode G) D) ≤ 1/(k:ℝ)^5 := by
  obtain ⟨b,hb⟩ := Readout.groups
  refine ⟨4*b+10000,?_⟩
  intro k hk ht
  obtain ⟨t,l,ht',hkt,hl,hsize⟩ := sizes hk ht
  obtain ⟨J,R,fj,dj,fr,dr,hj,hr,H,hH,hD⟩ := hb k t ht' (by omega) hkt
  rw [← hj] at hsize
  obtain ⟨Y,fy,dy,hs,C,G,hG,hB,_,hdec⟩ :=
    recursive_lift H hH (by rw [hj]; positivity) hr (by omega) hl hsize k (Fin k)
      (Fintype.card_fin _)
  have hy : Fintype.card Y ≤ 4*k := by omega
  obtain ⟨e,d,rfl,rfl,_,_,hf⟩ := C.common hk hy
  refine ⟨Y,fy,dy,G,fun y => indicator (C.dec (support y)),hy,hG.mono (by omega),?_,?_⟩
  · apply (hdec b hD).mono
    rw [add_mul,mul_comm 4,mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left b hy) _
  · rw [hB.bits]
    exact hf

theorem voting_family :
    ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → 20 ≤ Nat.clog 2 (Nat.clog 2 k) →
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (F : Family k 336 R),
      Fintype.card R ≤ 4*k ∧ Computes F.candidate (b*k) := by
  obtain ⟨g,hg⟩ := voting_matrix
  refine ⟨g+100000,?_⟩
  intro k hk ht
  obtain ⟨R,fr,dr,G,D,hy,hG,hd,hf⟩ := hg k hk ht
  obtain ⟨rows,he,hl⟩ := rows_of_network ((Batch.both_one (I := Fin k)).pair hG).1
  have hc : ∀ [DecidableEq R] (P : Fin k ⊕ R → Law Bool), (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure (encode (full G)) (fun y => D (y ∘ Sum.inr))) ≤
        1/(k:ℝ)^5 := by
    intro d P hp
    have hh : d = dr := Subsingleton.elim _ _
    subst d
    exact padded_common G D hf P hp
  let F : Family k 336 R := ⟨G,rows,by omega,by omega,hG,he,hl,fun y => D (y ∘ Sum.inr),hc⟩
  exact ⟨R,fr,dr,F,hy,candidate_computes G D hG hy hd⟩

end UnitaryQFT.Seed
