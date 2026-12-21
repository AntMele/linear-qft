import UnitaryQFT.Encoding.Signed

/-! Counting the subtraction terms by toggling the independent pivot bits.
All counts here are integers. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped symmDiff

variable {J O K Ω : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype Ω] {s t : ℕ}

def small (t : ℕ) (R : Finset J) := R.powerset.filter fun T => T.card ≤ t

def Toggle (R : Finset J) (p : Ω → Finset J) : Prop :=
  ∀ T ⊆ R, ∃ e : Ω ≃ Ω, ∀ w, p (e w) = T ∆ p w

omit [Fintype J] in
theorem count_toggle (t : ℕ) (R : Finset J) (p : Ω → Finset J)
    (hp : ∀ w, p w ⊆ R) (ht : Toggle R p) :
    2^R.card * (univ.filter fun w => (p w).card ≤ t).card =
      Fintype.card Ω * (small t R).card := by
  let f := fun T : Finset J => if T.card ≤ t then (1:ℕ) else 0
  have hc (T : Finset J) (hT : T ∈ R.powerset) :
      ∑ w, f (T ∆ p w) = (univ.filter fun w => (p w).card ≤ t).card := by
    obtain ⟨e,he⟩ := ht T (mem_powerset.mp hT)
    simp_rw [← he, Equiv.sum_comp e (fun w => f (p w))]
    simp [f]
  have hd (w : Ω) : ∑ T ∈ R.powerset, f (T ∆ p w) = (small t R).card := by
    have hu (T : Finset J) (hT : T ∈ R.powerset) : T ∆ p w ∈ R.powerset := by
      rw [mem_powerset] at *
      intro i hi
      rcases mem_symmDiff.mp hi with h|h
      · exact hT h.1
      · exact hp w h.1
    have h : ∑ T ∈ R.powerset, f (T ∆ p w) = ∑ T ∈ R.powerset, f T :=
      sum_bij' (fun T _ => T ∆ p w) (fun T _ => T ∆ p w)
        hu hu (by simp) (by simp) (by simp)
    rw [h]
    simp [f,small]
  have h := sum_congr (s₁ := R.powerset) rfl hc
  rw [sum_comm] at h
  simpa [hd] using h.symm

def supports (t : ℕ) (J : Type) [Fintype J] [DecidableEq J] :=
  (univ : Finset J).powerset.filter fun S => S ≠ ∅ ∧ S.card ≤ t

def marked (C P : Matrix O J ℤ) (rows : Finset J → Finset J) (S : Finset J) (w : O → Bool) :=
  supp 1 ((randomMap C P w - (randomMap C P w)ᵀ)ᵀ *ᵥ plane 0 S) ∩ rows S

theorem rare_of_pivots {C P : Matrix O J ℤ} {rows : Finset J → Finset J}
    (ht : ∀ S ∈ supports t J, Toggle (rows S) (marked C P rows S))
    (hs : ∀ S ∈ supports t J,
      (supports t J).card * (3 * s * toll t K) * (small t (rows S)).card ≤ 2^(rows S).card) :
    Rare s t K C P rows := by
  let n := (supports t J).card
  let a := 3 * s * toll t K
  let N := Fintype.card (O → Bool)
  let d := fun S => (univ.filter fun w => (marked C P rows S w).card ≤ t).card
  have he : ∑ w : O → Bool, (adm C P rows t w).card = ∑ S ∈ supports t J, d S := by
    have hh (w : O → Bool) : adm C P rows t w =
        (supports t J).filter (fun S => (marked C P rows S w).card ≤ t) := by
      ext S
      simp only [adm,masks,supports,marked,mem_filter,and_assoc]
    simp_rw [hh, card_filter]
    rw [sum_comm]
    simp [d]
  have hb (S : Finset J) (hS : S ∈ supports t J) : n * a * d S ≤ N := by
    have hv := count_toggle t _ _ (fun w => inter_subset_right) (ht S hS)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(rows S).card)
    calc
      _ = (n*a) * (2^(rows S).card * d S) := by ring
      _ = (n*a) * (N * (small t (rows S)).card) := by rw [show 2^(rows S).card * d S = _ from hv]
      _ = (n*a * (small t (rows S)).card) * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hs S hS)
  unfold Rare
  rw [← sum_mul,← mul_sum,he]
  suffices hh : a * (∑ S ∈ supports t J, d S) ≤ N by
    unfold a at hh
    convert hh using 1
    ring
  by_cases hn : supports t J = ∅
  · simp [hn]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
  rw [← mul_assoc,mul_sum]
  simpa [n] using sum_le_sum hb

end UnitaryQFT.Encoding
