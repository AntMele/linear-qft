import UnitaryQFT.Encoding.Dyadic

/-! Exact normalization of the whole signed average. The size condition
bounds only the number of admissible subtraction terms, averaged over
the independent bits of the skew matrix. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y I J K O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O] {s t j : ℕ}

theorem test_full {q : K → ℤ} (hq : ∀ i, (2:ℤ)^j ∣ q i) (hj : j < s) (t : ℕ)
    (F : Y → X → ℂ) (p : V K s → Y) :
    Tickets F (volume s K * toll t K)
      (fun x => (volume s K : ℂ) * test (j+1) t q (fun z => F (p (align s z)) x)) := by
  have he : volume s K = volume (s-(j+1)) K * volume (j+1) K := by
    unfold volume
    rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hj]
  rw [he,Nat.cast_mul]
  simp only [mul_assoc]
  exact (test_tickets hq t F (fun z => p (align s z))).mulNat _

abbrev Payload (J O K : Type) (s : ℕ) := (V J s × (O → Bool)) × V K s

def sample (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (f : Pair s → ℂ) (v : Payload J O K s) (x : Input I s) :=
  localProduct f (selected G H C P E (((x,v.1.1),v.1.2),v.2))

def adm (C P : Matrix O J ℤ) (rows : Finset J → Finset J) (t : ℕ) (w : O → Bool) :=
  masks (randomMap C P w - (randomMap C P w)ᵀ) rows t

def Rare (s t : ℕ) (K : Type) [Fintype K] (C P : Matrix O J ℤ) (rows : Finset J → Finset J) :=
  3 * ∑ w : O → Bool, s * (adm C P rows t w).card * toll t K ≤ Fintype.card (O → Bool)

theorem per_shift (L : Matrix J J ℤ) (E : Matrix K J ℤ) (rows : Finset J → Finset J)
    (F : Y → X → ℂ) (p : V K s → Y) (t : ℕ) :
    Tickets F (volume s K * (1 + s * (masks L rows t).card * toll t K))
      (fun x => (volume s K : ℂ) * (F (p 0) x -
        ∑ j ∈ range s, ∑ S ∈ masks L rows t, test (j+1) t (E *ᵥ plane j S)
          (fun z => F (p (align s z)) x))) := by
  have hh (j : ℕ) (hj : j ∈ range s) := Tickets.sum (F := F)
    (masks L rows t) (fun _ => volume s K * toll t K)
    (fun S x => (volume s K : ℂ) * test (j+1) t (E *ᵥ plane j S)
      (fun z => F (p (align s z)) x))
    (fun S _ => test_full (plane_dvd E S) (mem_range.mp hj) t F p)
  have hc := Tickets.sum (range s) _ _ hh
  have hv := ((Tickets.atom F (p 0)).mulNat (volume s K)).sub hc
  simp only [sum_const,card_range,smul_eq_mul,← Finset.mul_sum,mul_one] at hv
  rw [show volume s K * (1 + s * (masks L rows t).card * toll t K) =
    volume s K + s*((masks L rows t).card*(volume s K*toll t K)) by ring]
  simpa only [mul_sub] using hv

omit [DecidableEq I] in
theorem mask_tickets (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) (rows : Finset J → Finset J)
    (t : ℕ) (w : O → Bool) :
    let M := randomMap C P w
    Tickets (sample G H C P E f)
      (volume s J * (volume s K * (1+s*(adm C P rows t w).card*toll t K)))
      (fun x => (volume s J : ℂ) * ((volume s K : ℂ) *
        implemented t G H (M-Mᵀ) E rows (reps x.1) (reps x.2) f (Batch.residual f))) := by
  let M := randomMap C P w
  have hc := Tickets.sum (F := sample G H C P E f) (univ : Finset (V J s)) _ _
    (fun r _ => per_shift (M-Mᵀ) E rows (sample G H C P E f) (fun z => ((r,w),z)) t)
  simp only [sum_const, card_univ, smul_eq_mul, V,Fintype.card_fun,card_word,
    ← Finset.mul_sum] at hc
  dsimp only
  simp_rw [implemented_outputs G H C P E w _ rows t f hf]
  have hdiv (x y : ℂ) :
      ((volume s J:ℂ)) * (y * (x / ((2:ℂ)^s)^Fintype.card J)) = y*x := by
    unfold volume
    push_cast
    field_simp
  simp only [hdiv]
  exact hc

def selectorBits (s : ℕ) (J O K : Type) [Fintype J] [Fintype O] [Fintype K] :=
  2 + Fintype.card O + s * Fintype.card J + s * Fintype.card K

theorem Tickets.congr {F : Y → X → ℂ} {f g : X → ℂ} {m : ℕ} (h : Tickets F m f)
    (he : ∀ x, f x = g x) : Tickets F m g := by rw [← funext he]; exact h

omit [DecidableEq I] in
theorem batch_tickets (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) (rows : Finset J → Finset J)
    (hr : Rare s t K C P rows) :
    Tickets (sample G H C P E f) (2^selectorBits s J O K)
      (fun x => (2:ℂ)^selectorBits s J O K * batch t G H (randomMap C P) E rows f x x) := by
  have hc := (Tickets.sum univ _ _ (fun w _ => mask_tickets G H C P E f hf rows t w)).mulNat 3
  have hpow : 2^selectorBits s J O K =
      4 * Fintype.card (O → Bool) * volume s J * volume s K := by
    simp only [selectorBits,volume,pow_add,pow_mul,Fintype.card_fun,Fintype.card_bool]
    rfl
  rw [hpow]
  simp only [← mul_sum, sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hc
  refine (Tickets.mono hc ?_).congr ?_
  · unfold Rare at hr
    nlinarith [Nat.mul_le_mul_right (volume s J * volume s K) hr]
  · intro x
    rw [batch,diagonal_apply_eq,averaged,← Nat.cast_ofNat (R := ℂ) (n := 2),← Nat.cast_pow,hpow]
    push_cast
    field_simp

end UnitaryQFT.Encoding
