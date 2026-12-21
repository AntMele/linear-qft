/-
Copyright (c) 2026 Edward Lockhart, Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth, Davide Paglieri, Samuel Schlesinger
-/
-- Adapted for Lean 4.24 from CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign in CSLib Frontier.
-- See LICENSE and README.md in this directory.
import Mathlib


/-!
# Real-root sign-change and nodal-product sign lemmas

Shared sign lemmas for real polynomials and ordered finite products of differences:

* `Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg`: a real polynomial with strictly
  opposite signs at `a < b` has a root in `(a, b)`.
* `Cslib.ForMathlib.Polynomial.neg_one_pow_mul_prod_sub`: flips the sign of the trailing `r - m`
  factors in `(-1) ^ (r - m) * ∏ i : Fin r, (t - x i)`.
-/

section

open Finset
open scoped Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- A real polynomial with strictly opposite signs at `a < b` has a root in `(a, b)`. -/
theorem exists_root_Ioo_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hprod : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have hne_a : p.eval a ≠ 0 := left_ne_zero_of_mul hprod.ne
  have hne_b : p.eval b ≠ 0 := right_ne_zero_of_mul hprod.ne
  have hmem : ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
    rcases lt_or_gt_of_ne hne_a with hneg | hpos
    · exact intermediate_value_Icc hab.le hcont ⟨hneg.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨by nlinarith, hpos.le⟩
  obtain ⟨x, hxIcc, hxeq⟩ := hmem
  exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 fun h => hne_a (h ▸ hxeq),
    lt_of_le_of_ne hxIcc.2 fun h => hne_b (h.symm ▸ hxeq)⟩, hxeq⟩

/-- Rewrites `(-1)^(r - m) * ∏ i, (t - x i)` by flipping the sign of the last `r - m` factors. -/
theorem neg_one_pow_mul_prod_sub {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) (t : R)
    (m : ℕ) :
    (-1 : R) ^ (r - m) * ∏ i : Fin r, (t - x i) =
      (∏ i ∈ univ.filter (fun i : Fin r => i.val < m), (t - x i)) *
        (∏ i ∈ univ.filter (fun i : Fin r => m ≤ i.val), (x i - t)) := by
  let s1 : Finset (Fin r) := univ.filter fun i => i.val < m
  let s2 : Finset (Fin r) := univ.filter fun i => m ≤ i.val
  have hdisj : Disjoint s1 s2 := disjoint_left.mpr fun i h1 h2 => by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : s1 ∪ s2 = univ := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard2 : #s2 = r - m := by
    let f : Fin r → ℕ := fun i => i.val
    have him : s2.image f = Ico m r := by
      ext k
      simp only [s2,mem_image,mem_filter,mem_univ,true_and,mem_Ico,f]
      exact ⟨fun ⟨i,hi,he⟩ => he ▸ ⟨hi,i.isLt⟩,
        fun ⟨hl,hu⟩ => ⟨⟨k,hu⟩,hl,rfl⟩⟩
    rw [← card_image_of_injective s2 (show Function.Injective f from Fin.val_injective),
      him,Nat.card_Ico]
  have h2 : (-1 : R) ^ (r - m) * ∏ i ∈ s2, (t - x i) = ∏ i ∈ s2, (x i - t) := by
    rw [← hcard2, ← Finset.prod_neg]
    exact Finset.prod_congr rfl fun _ _ => by ring
  calc (-1 : R) ^ (r - m) * ∏ i : Fin r, (t - x i)
      = (-1 : R) ^ (r - m) * ∏ i ∈ s1 ∪ s2, (t - x i) := by rw [hunion]
    _ = (∏ i ∈ s1, (t - x i)) * ((-1 : R) ^ (r - m) * ∏ i ∈ s2, (t - x i)) := by
        rw [Finset.prod_union hdisj]
        ring
    _ = (∏ i ∈ s1, (t - x i)) * (∏ i ∈ s2, (x i - t)) := by rw [h2]

end Cslib.ForMathlib.Polynomial
