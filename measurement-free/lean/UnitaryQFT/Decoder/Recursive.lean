import UnitaryQFT.Decoder.Majority
import UnitaryQFT.Decoder.CheckCost
import UnitaryQFT.Decoder.DecCost

/-! Recursive protection of all check positions. The bounds here concern
the length, encoder cost and probability of failure of the code. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open Encoding (Computes)
variable {k l : ℕ}

/-- Cost of correcting one group when its checks are given. -/
def Checks.cost {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (H : Checks k J R) (b : ℕ) :=
  Computes (fun x : (R → Bool) × (J → Bool) =>
    indicator (H.dec (support x.1) (support x.2))) (b * Fintype.card J)

/-- Only the cost of the group decoder is conditional. The repetition
and all intermediate operations are charged in this induction. -/
theorem recursive_code {J R : Type} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (H : Checks k J R)
    (hH : Computes (fun x => indicator (H.enc (support x))) (405 * Fintype.card J))
    (hj : 0 < Fintype.card J) (hr : 256 * Fintype.card R = 81 * Fintype.card J)
    (hk : 0 < k) (hl : k ≤ 2^l) (hb : 2*Fintype.card J*(2*l+1)^2 ≤ k)
    (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (he : Fintype.card I = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
      Fintype.card Y ≤ 3*n+k ∧ ∃ C : Code k I Y,
        Computes (fun x => indicator (C.enc (support x))) (405*Fintype.card Y) ∧
        ∀ b : ℕ, H.cost b →
          Computes (fun x => indicator (C.dec (support x))) (b*Fintype.card Y + 10000*k) := by
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases h : 2*Fintype.card J ≤ n
    · obtain ⟨g,ha,hg,hw⟩ := group_sizes hj h hr
      have hi : Fintype.card I ≤ Fintype.card (Fin g × J) := by
        rwa [he,Fintype.card_prod,Fintype.card_fin]
      obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hi
      obtain ⟨Y,fy,dy,hs,C,hC,hD⟩ := ih _ hg (Fin g × R) (by simp)
      let D := protectedCode H C
      refine ⟨_,_,_,?_,D.shorten a,?_,?_⟩
      · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        omega
      · apply (fast_shorten a D (fast_protect H C hH hC)).mono
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        exact le_of_eq (by ring)
      · intro b hb'
        apply (decode_shorten a D (decode_protect H C hb' (hD b hb'))).mono
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        exact le_of_eq (by ring)
    · have hsmall : n*(2*l+1)^2 ≤ k :=
        (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans hb
      refine ⟨_,_,_,?_,Repeat.code I hk hl,(fast_repetition I hk hl).mono (Nat.zero_le _),?_⟩
      · rw [Fintype.card_prod,Fintype.card_fin,he]
        exact ((Nat.mul_le_mul_left n (by nlinarith : 2*l+1 ≤ (2*l+1)^2)).trans hsmall).trans
          (by omega)
      · intro b _
        apply (majority_cost I l).mono
        rw [he,Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ hsmall).trans (by omega)

/-- The set of bad noise patterns is common to all messages. -/
theorem independent_bits (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (a : Fin k ↪ Y)
    (enc : Bits k → Y → Bool) (dec : (Y → Bool) → Bits k),
    Fintype.card Y ≤ 4*k ∧ Computes enc (1620*k) ∧ (∀ x i, enc x (a i) = x i) ∧
    (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
    ∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  obtain ⟨t,l,ht',hkt,hl,hb⟩ := sizes hk ht
  obtain ⟨J,R,fj,dj,fr,dr,hj,hr,H,hH⟩ := fast_checks ht' (by omega : 0 < k) hkt
  rw [← hj] at hb
  obtain ⟨Y,fy,dy,hs,C,hC,_⟩ := recursive_code H hH (by rw [hj]; positivity) hr
    (by omega) hl hb k (Fin k) (Fintype.card_fin _)
  have hy : Fintype.card Y ≤ 4*k := by omega
  obtain ⟨e,d,rfl,_,he,hd,hf⟩ := C.common hk hy
  exact ⟨Y,fy,dy,C.data,_,d,hy,hC.mono (by omega),he,hd,hf⟩

end UnitaryQFT.Voting
