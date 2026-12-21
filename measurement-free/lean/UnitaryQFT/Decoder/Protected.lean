import UnitaryQFT.Decoder.Marginal
import UnitaryQFT.Decoder.VoteDecode

/-! The final union bound in Appendix F. Each block is analyzed with
the correct checks. There is no conditioning on success in another
block, and the error event is common to all transmitted messages. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {t g b k l : ℕ}

def blockFailure (Q : Partitions J) (t : ℕ) (e : J → Bool) :=
  ∃ X : Finset J, Q.decode (Q.checks X) (X ∆ support e) t ≠ X

def terminalFailure (l : ℕ) (e : Fin (2*l+1) → Bool) := l+1 ≤ (support e).card

omit [DecidableEq J] in
private theorem sum_bound (hk : 2 ≤ k) (hm : g * Fintype.card J + b ≤ 3*k) :
    (g:ℝ) * (Fintype.card J / (k:ℝ)^8) + b * (1 / (k:ℝ)^8) ≤ 1 / (k:ℝ)^5 := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (g:ℝ) * Fintype.card J + b ≤ 3*k := by exact_mod_cast hm
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,← add_div]
  have hn : (0:ℝ) < k := by linarith
  calc
    _ ≤ (k:ℝ)^3 / k^8 := by
      gcongr
      nlinarith [mul_nonneg hn.le (show 0 ≤ (k:ℝ)^2-3 by nlinarith)]
    _ = _ := by field_simp

theorem protected_failure (Q : Partitions J) {mate : Mate J} (sep : Q.Separated mate t)
    (hk : 2 ≤ k) (ht : k ≤ 2^(2^t)) (hl : k ≤ 2^l)
    (hm : g * Fintype.card J + b ≤ 3*k)
    (a : Fin g → (J ↪ I)) (r : Fin b → (Fin (2*l+1) ↪ I))
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (fun e =>
      (∃ i, blockFailure Q t (e ∘ a i)) ∨ (∃ i, terminalFailure l (e ∘ r i))) ≤ 1 / (k:ℝ)^5 := by
  let A (i : Fin g) (e : I → Bool) := blockFailure Q t (e ∘ a i)
  let B (i : Fin b) (e : I → Bool) := terminalFailure l (e ∘ r i)
  have ha (i : Fin g) : (independent P).prob (A i) ≤ Fintype.card J / (k:ℝ)^8 := by
    unfold A
    rw [selected_prob P (a i) (blockFailure Q t)]
    exact Q.decode_failure sep _ (fun j => hp _) (by omega) ht
  have hb (i : Fin b) : (independent P).prob (B i) ≤ 1 / (k:ℝ)^8 := by
    unfold B
    rw [selected_prob P (r i) (terminalFailure l)]
    exact majority_failure _ (fun j => hp _) (by omega) hl (Fintype.card_fin _)
  refine (Law.union_two _ _ _).trans ((add_le_add
    ((Law.union _ A).trans (sum_le_sum (fun i _ => ha i)))
    ((Law.union _ B).trans (sum_le_sum (fun i _ => hb i)))).trans ?_)
  rw [sum_const,sum_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  exact sum_bound hk hm

/-- Interface with the error model used for the Fourier estimates.
The implementation must supply the partition and the deterministic
argument that correct checks propagate back through the recursion. -/
theorem common_bound (Q : Partitions J) {mate : Mate J} (sep : Q.Separated mate t)
    (hk : 2 ≤ k) (ht : k ≤ 2^(2^t)) (hl : k ≤ 2^l)
    (hm : g * Fintype.card J + b ≤ 3*k)
    (a : Fin g → (J ↪ I)) (r : Fin b → (Fin (2*l+1) ↪ I))
    (enc : Bits k → I → Bool) (dec : (I → Bool) → Bits k)
    (correct : ∀ e : I → Bool, (∀ i, ¬blockFailure Q t (e ∘ a i)) →
      (∀ i, ¬terminalFailure l (e ∘ r i)) →
      ∀ x, dec (fun j => enc x j ^^ e j) = x)
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (commonFailure enc dec) ≤ 1 / (k:ℝ)^5 := by
  refine (Law.prob_mono _ ?_).trans (protected_failure Q sep hk ht hl hm a r P hp)
  rintro e ⟨x,hx⟩
  by_contra! h
  exact hx (correct e h.1 h.2 x)

end UnitaryQFT.Voting
