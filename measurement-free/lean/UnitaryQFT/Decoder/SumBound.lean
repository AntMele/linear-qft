import Mathlib.Tactic

/-! Summing the gate budgets over all scales of Appendix F.
The first sum counts comparisons between colors, the second merges
between levels. A polynomial tail estimate gives a bound independent
of both the number of levels and the group size. -/
namespace UnitaryQFT.Voting
open Finset

private theorem scale_sum (t a L : ℕ) (f : ℕ → ℕ)
    (hf : ∀ u ∈ Icc a t, f u * 2^u ≤ L*(16+u)^4) :
    ∑ u ∈ Icc a t, f u ≤ 4*16^4*L := by
  let g (u : ℕ) := if u ∈ Icc a t then f u else 0
  have hg (u : ℕ) : g u * 2^u ≤ L*(16+u)^4 := by
    unfold g
    split
    · exact hf u ‹_›
    · simp
  have tail (n : ℕ) :
      (∑ u ∈ range n, g u)*2^n + 4*L*(16+n)^4 ≤ 4*16^4*L*2^n := by
    induction n with
    | zero => simp [mul_comm,mul_left_comm,mul_assoc]
    | succ n ih =>
      have hr : 4*L*(16+(n+1))^4 ≤ 6*L*(16+n)^4 := by
        ring_nf
        omega
      rw [sum_range_succ,pow_succ]
      nlinarith only [ih, hr, hg n]
  have hs : ∑ u ∈ range (t+1), g u = ∑ u ∈ Icc a t, f u := by
    unfold g
    rw [← sum_filter]
    congr 1
    ext i
    simp
    omega
  have hh := tail (t+1)
  rw [hs] at hh
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hh) (by positivity)

theorem decoder_sum :
    ∃ C : ℕ, ∀ t L : ℕ, ∀ f : ℕ → ℕ,
      (∀ u ∈ Icc 1 t, f u * 2^(8*(u/8)) ≤ L*(1+u)*(1+8*u)^3) →
        ∑ u ∈ Icc 1 t, f u ≤ C*L := by
  refine ⟨4*16^4*(128*8^3),fun t L f hf => ?_⟩
  rw [Nat.mul_assoc (4*16^4)]
  apply scale_sum
  intro u hu
  calc
    _ ≤ f u * 2^(8*(u/8)+7) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ L*(1+u)*(1+8*u)^3 * 2^7 := by
      rw [pow_add,← mul_assoc]
      exact Nat.mul_le_mul_right _ (hf u hu)
    _ ≤ L*(16+u)*(8*(16+u))^3 * 2^7 := by gcongr <;> omega
    _ = _ := by ring

theorem decoder_merge_sum :
    ∃ C : ℕ, ∀ t L : ℕ, ∀ f : ℕ → ℕ,
      (∀ u ∈ Icc 2 t, f u * 2^(8*(u-1)) ≤ L*(1+u)*(1+8*u)^2) →
        ∑ u ∈ Icc 2 t, f u ≤ C*L := by
  refine ⟨4*16^4*8^3,fun t L f hf => ?_⟩
  rw [Nat.mul_assoc (4*16^4)]
  apply scale_sum
  intro u hu
  have := (mem_Icc.mp hu).1
  calc
    _ ≤ f u * 2^(8*(u-1)) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ L*(1+u)*(1+8*u)^2 := hf u hu
    _ ≤ L*(1+u)*(1+8*u)^3 := by gcongr <;> omega
    _ ≤ L*(16+u)*(8*(16+u))^3 := by gcongr <;> omega
    _ = _ := by ring

end UnitaryQFT.Voting
