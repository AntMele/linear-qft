import UnitaryQFT.Shifts.SeedUniform

/-!
Projected norm bound for the descending circuit of Appendix G.
Only the factorization of the signs in its transcript formula is
required. Each plane contributes its Hadamard sign and an arbitrary
phase depending on its own syndrome and on the lower mask planes.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Real Classical ComplexConjugate

variable {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}

def charBit (s r : Bool) : ℂ := if s && r then -1 else 1

def character (s r : R → Bool) : ℂ := ∏ i, charBit (s i) (r i)

theorem char_zero (r t : R → Bool) (h : r ≠ t) :
    ∑ s, character s r * conj (character s t) = 0 := by
  simp only [character, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s => charBit s (r i) * conj (charBit s (t i)))]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  cases hr : r i <;> cases ht : t i <;> simp [hr,ht,charBit] at *

omit [DecidableEq R] in
theorem amplitude_norm {I : Type} [Fintype I] (a : Fin m → I → ℝ) (e x : Planes I m) :
    ‖amplitude a e x‖ = 1 := by
  simp only [amplitude,signAmplitude,norm_prod,signTerm,norm_mul]
  apply prod_eq_one
  intro j _
  apply prod_eq_one
  intro i _
  split_ifs <;> simp

/-- A unitary mask transform may introduce a phase at each plane
depending on that plane's syndrome and on lower mask bits. -/
structure Twist (g : Planes R m → Planes R m → ℂ) where
  phase : Planes R m → ℂ
  offset : Fin m → Planes R m → (R → Bool) → ℂ
  offset_norm : ∀ j r s, ‖offset j r s‖ = 1
  lower : ∀ j r t, (∀ l, l < j → r l = t l) → offset j r = offset j t
  split : ∀ r s, g r s = phase r * ∏ j, (character (s j) (r j) * offset j r (s j))

variable {g : Planes R m → Planes R m → ℂ}

theorem Twist.orthogonal (H : Twist g) (r t : Planes R m) (h : r ≠ t) :
    ∑ s, g r s * conj (g t s) = 0 := by
  let f := fun j x => (character x (r j) * H.offset j r x) *
    conj (character x (t j) * H.offset j t x)
  have he (s) : g r s * conj (g t s) =
      H.phase r * conj (H.phase t) * ∏ j, f j (s j) := by
    rw [H.split, H.split,map_mul,map_prod]
    unfold f
    simp only [prod_mul_distrib]
    ring
  simp_rw [he]
  rw [← mul_sum, ← Fintype.prod_sum f]
  let S := univ.filter (fun i => r i ≠ t i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.min' hs
  have hj : r j ≠ t j := (mem_filter.mp (S.min'_mem hs)).2
  have hl : H.offset j r = H.offset j t := by
    apply H.lower
    exact fun l hlt => of_not_not fun hne => (not_le_of_gt hlt)
      (S.min'_le l (mem_filter.mpr ⟨mem_univ _,hne⟩))
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ j)
  rw [← char_zero _ _ hj]
  refine sum_congr rfl fun s _ => ?_
  unfold f
  rw [map_mul,hl,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,H.offset_norm]
  simp

theorem Twist.energy_eq (H : Twist g) (hg : ∀ r s, ‖g r s‖ = 1) :
    ∑ s, ‖(∑ r, g r s) / (Fintype.card (Planes R m) : ℂ)‖^2 = 1 := by
  let n := Fintype.card (Planes R m)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [norm_div,div_pow,Complex.norm_natCast]
  rw [← sum_div,div_eq_iff (pow_ne_zero 2 hn),one_mul]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
  rw [sum_comm]
  have hr (r : Planes R m) : ∑ s, ∑ t, g r s * conj (g t s) = (n:ℂ) := by
    rw [sum_comm,sum_eq_single r]
    · simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hg,n]
    · exact fun t _ h => H.orthogonal r t (Ne.symm h)
    · simp
  simp_rw [hr]
  rw [sum_const,card_univ,nsmul_eq_mul,Complex.ofReal_pow,Complex.ofReal_natCast,sq]

namespace Family
variable {k C w : ℕ} {D : Type} [Fintype D]
variable (F : Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
variable (M : (D × Planes R m) ≃ Planes (Fin k ⊕ R) m)

def twist (u : D) (r s : Planes R m) := amplitude a (F.guess s) (M (u,r))

omit [Fintype D] in
theorem accepted_norm (L : ℝ) (u : D) (H : Twist (F.twist a M u)) :
    ∑ s, ‖F.accepted a M L u s‖^2 ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (H.energy_eq (fun _ _ => amplitude_norm _ _ _)).le
  intro s _
  unfold accepted
  split
  · exact le_rfl
  · simp [sq_nonneg]

theorem uniform_of_twist [Nonempty D] (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (ht : ∀ u, Twist (F.twist a M u)) (e : D ≃ D) :
    ‖(∑ t, ∑ s, F.accepted a M L (e t) s * conj (F.accepted a M L t s)) /
      (Fintype.card D : ℂ) - 1‖ ≤ 2*eta k m L :=
  F.uniform a M hw h hl (fun u => F.accepted_norm a M L u (ht u)) e

end Family
end UnitaryQFT.Seed
