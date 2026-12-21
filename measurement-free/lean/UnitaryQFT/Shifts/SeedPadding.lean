import UnitaryQFT.Shifts.SeedGuarantee

/-! Adding systematic coordinates preserves the common decoding event
when the decoder reads only the original block. -/
noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Classical

variable {k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem padded_common (A : Matrix R (Fin k) ℤ) (D : (R → Bool) → Bits k)
    (hc : ∀ P : R → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
      (independent P).prob (commonFailure (encode A) D) ≤ 1/(k:ℝ)^5)
    (P : Fin k ⊕ R → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (commonFailure (encode (full A)) (fun y => D (y ∘ Sum.inr))) ≤
      1/(k:ℝ)^5 := by
  let split : (Bits k × (R → Bool)) ≃ (Fin k ⊕ R → Bool) :=
    ⟨fun z => Sum.elim z.1 z.2, fun e => (e ∘ Sum.inl,e ∘ Sum.inr),
      fun _ => rfl, fun e => funext fun i => by cases i <;> rfl⟩
  apply le_trans _ (hc (P ∘ Sum.inr) (fun i => hp (.inr i)))
  apply le_of_eq
  rw [Law.prob,← split.sum_comp,Fintype.sum_prod_type]
  have h (x : Bits k) (y : R → Bool) :
      commonFailure (encode (full A)) (fun z => D (z ∘ Sum.inr)) (split (x,y)) =
        commonFailure (encode A) D y := rfl
  simp only [h,independent,Fintype.prod_sum_type]
  rw [sum_comm,Law.prob]
  refine sum_congr rfl fun y _ => ?_
  split
  · change (∑ x, (independent (P ∘ Sum.inl)).mass x *
        (independent (P ∘ Sum.inr)).mass y) = (independent (P ∘ Sum.inr)).mass y
    rw [← sum_mul,Law.total,one_mul]
  · simp

end UnitaryQFT.Seed
