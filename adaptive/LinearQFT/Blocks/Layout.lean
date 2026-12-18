import LinearQFT.Blocks.Truncation

/-!
The block layout records both the input width and the number of blocks.
The last block may have any positive width at most b. The type prevents
counting a spurious coupling, or padding the input with extra qubits.
-/

noncomputable section
namespace LinearQFT.Blocks

inductive Layout (b : ℕ) : ℕ → ℕ → Type
  | last {a : ℕ} (pos : 0 < a) (short : a ≤ b) : Layout b a 1
  | more {q L : ℕ} (pos : 0 < b) (tail : Layout b q L) : Layout b (b+q) (L+1)

def copies (L : ℕ) : ℕ := 2*L - 1
def truncError (b L : ℕ) : ℝ := ((L-2 : ℕ) : ℝ) * oneError b

theorem truncError_nonneg (b L : ℕ) : 0 ≤ truncError b L :=
  mul_nonneg (Nat.cast_nonneg _) (oneError_pos _).le

variable {b n L : ℕ}

theorem layout_exists (hb : 0 < b) (hn : 0 < n) :
    ∃ L, Nonempty (Layout b n L) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ b
    · exact ⟨1, ⟨.last hn h⟩⟩
    obtain ⟨L, ⟨tail⟩⟩ := ih (n-b) (by omega) (by omega)
    refine ⟨L+1, ?_⟩
    have H := Layout.more hb tail
    rw [Nat.add_sub_of_le (by omega : b ≤ n)] at H
    exact ⟨H⟩

namespace Layout

theorem dimensions (s : Layout b n L) :
    0 < L ∧ 0 < n ∧ 0 < b ∧ (L-1)*b < n ∧ n ≤ L*b := by
  induction s with
  | last h ha => simp [h, ha, h.trans_le ha]
  | @more q L hb _ ih =>
    have hh : L = L-1+1 := by omega
    have hm : L*b = (L-1)*b + b := by nth_rw 1 [hh]; rw [add_mul, one_mul]
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    omega

theorem count_le (s : Layout b n L) : L ≤ n := by
  have hd := s.dimensions
  have := Nat.mul_le_mul_left (L-1) hd.2.2.1
  omega

theorem copies_bound (s : Layout b n L) :
    n ≤ copies L * b ∧ copies L * b ≤ 2*n + b := by
  have hd := s.dimensions
  have hc : copies L = (L-1)+(L-1)+1 := by unfold copies; omega
  have he : L*b = (L-1)*b + b := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  rw [hc, add_mul, add_mul, one_mul]
  omega

/-- Recursive circuit with the adjacent couplings only. -/
def approx : {n L : ℕ} → Layout b n L → Sq (Word n)
  | _, _, .last .. => qft _
  | _, _, .more _ s => step (qft b) (retained b) (approx s)

/-- Reinstating every omitted phase gives the exact QFT. -/
def untruncated : {n L : ℕ} → Layout b n L → Sq (Word n)
  | _, _, .last .. => qft _
  | _, _, .more _ s => step (qft b) full (untruncated s)

theorem exact_factorization (s : Layout b n L) : s.untruncated = qft n := by
  induction s with
  | last => rfl
  | more _ _ ih => rw [untruncated, ih, ← exact_step]

theorem iso (s : Layout b n L) : IsIso s.approx := by
  induction s with
  | last => exact qft_iso _
  | more _ _ ih => exact step_iso (qft_iso _) (norm_retained b) ih

/-- The factor L−2 is truncated at zero in the natural numbers. -/
theorem error (s : Layout b n L) : Near s.approx (qft n) (truncError b L) := by
  induction s with
  | last => simpa [truncError] using near_self (qft _)
  | @more q L hb tail ih =>
    rw [approx, exact_step b q]
    have h := tail.dimensions
    by_cases hL : L = 1
    · subst L
      have hq : q ≤ b := by simpa using h.2.2.2.2
      have hx (j : Word b) (y : Word q) : ‖retained b j y - full j y‖ ≤ 0 := by
        rw [retained_short hq, sub_self, norm_zero]
      exact (step_near (qft_iso _) (norm_retained b) (qft_iso q) le_rfl hx
        (truncError_nonneg b 1) ih).mono (by simp [truncError])
    · refine (step_near (qft_iso _) (norm_retained b) (qft_iso q)
        (oneError_pos b).le (retained_error b) (truncError_nonneg b L) ih).mono ?_
      unfold truncError
      rw [show L+1-2 = L-2+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem diamond (s : Layout b n L) :
    (Process.single s.approx).DiamondLE (fourierChannel n) (2 * truncError b L) :=
  Process.DiamondLE.unitaries s.iso (qft_iso _) s.error (truncError_nonneg b L)

end Layout
end LinearQFT.Blocks
