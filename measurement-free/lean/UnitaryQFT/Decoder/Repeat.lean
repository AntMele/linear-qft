import UnitaryQFT.Decoder.Marginal
import UnitaryQFT.Decoder.Code

/-! The terminal repetition code in Appendix F. Every message
decodes correctly whenever each block contains at most l flips. -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {l k : ℕ}

namespace Repeat

abbrev Copies (l : ℕ) := Fin (2*l+1)

def row (l : ℕ) (i : I) : Copies l ↪ I × Copies l :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

def encode (l : ℕ) (X : Finset I) : Finset (I × Copies l) :=
  univ.filter (fun y => y.1 ∈ X)

def decode (l : ℕ) (Y : Finset (I × Copies l)) : Finset I :=
  univ.filter fun i => l+1 ≤ (univ.filter fun j => (i,j) ∈ Y).card

theorem linear (l : ℕ) (X E : Finset I) :
    encode l (X ∆ E) = encode l X ∆ encode l E := by
  ext j
  simp [encode,mem_symmDiff]

theorem correct (e : I × Copies l → Bool)
    (h : ∀ i, (support (e ∘ row l i)).card ≤ l) (X : Finset I) :
    decode l (encode l X ∆ support e) = X := by
  ext i
  rw [decode,mem_filter]
  simp only [mem_univ,true_and]
  have hi := h i
  by_cases hx : i ∈ X
  · have he : (univ.filter fun j : Copies l => (i,j) ∈ encode l X ∆ support e) =
        univ \ support (e ∘ row l i) := by
      ext j
      simp [encode,support,mem_symmDiff,hx,row]
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact iff_of_true (by omega) hx
  · have he : (univ.filter fun j : Copies l => (i,j) ∈ encode l X ∆ support e) =
        support (e ∘ row l i) := by
      ext j
      simp [encode,support,mem_symmDiff,hx,row]
    rw [he]
    exact iff_of_false (by omega) hx

theorem failure (hk : 0 < k) (hl : k ≤ 2^l)
    (P : I × Copies l → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (fun e => ∃ X, decode l (encode l X ∆ support e) ≠ X) ≤
      (Fintype.card (I × Copies l) : ℝ) / (k:ℝ)^8 := by
  let bad (b : Copies l → Bool) := l+1 ≤ (support b).card
  let event (i : I) (e : I × Copies l → Bool) := bad (e ∘ row l i)
  have he (i : I) : (independent P).prob (event i) ≤ 1 / (k:ℝ)^8 := by
    unfold event
    rw [selected_prob P (row l i) bad]
    exact majority_failure _ (fun j => hp _) hk hl (Fintype.card_fin _)
  refine (Law.prob_mono _ ?_).trans ((Law.union _ event).trans
    ((sum_le_sum (fun i _ => he i)).trans ?_))
  · rintro e ⟨X,hX⟩
    by_contra hn
    push Not at hn
    exact hX (correct e (fun i => Nat.le_of_not_gt (hn i)) X)
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos

end Repeat

def Repeat.code (I : Type) [Fintype I] [DecidableEq I] {k l : ℕ}
    (hk : 0 < k) (hl : k ≤ 2^l) : Code k I (I × Fin (2*l+1)) := by
  let data : I ↪ I × Fin (2*l+1) := ⟨fun i => (i,0), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨data,Repeat.encode l,Repeat.decode l,?_,Repeat.linear l,Repeat.failure hk hl⟩
  intro X i
  simp [data,Repeat.encode]

theorem repetition (I : Type) [Fintype I] [DecidableEq I] {k l : ℕ}
    (hk : 0 < k) (hl : k ≤ 2^l) : Nonempty (Code k I (I × Fin (2*l+1))) :=
  ⟨Repeat.code I hk hl⟩

end UnitaryQFT.Voting
