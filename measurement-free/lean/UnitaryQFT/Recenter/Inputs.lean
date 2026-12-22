import UnitaryQFT.Recenter.Stability

/-! Classical input to the coherent inverse-power construction.
The array contains only 2^s short rows. Their fractional digits
are padded with zeros when a longer string is requested. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

open Fast

structure Block where
  rows : Row
  fractional : ℕ

noncomputable def Block.entry (r : Block) (j : ℕ) := (r.rows j).val r.fractional

noncomputable def Block.loss (r : Block) (s p : ℕ) (u : Gaussian) :=
  Inverse.recentered (2^p) (2^s-1) r.entry (u.val (2^p))

def build (a : Poly s) (d p : ℕ) : Charged Block :=
  let r := prepare a d p
  ⟨⟨r.out,denom s d p⟩,r.cost⟩

theorem entry_eq (a : Poly s) (d p : ℕ) {j : ℕ} (hj : j < 2^s) :
    (build a d p).out.entry j = U a d p j := by
  simp only [build,Block.entry,prepare_eq]
  exact table_correct a d p hj

theorem loss_eq (a : Poly s) (d p : ℕ) :
    (build a d p).out.loss s p (long s p).out = delta a d p := by
  unfold Block.loss delta Inverse.recentered
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at hj
  rw [entry_eq _ _ _ (mem_range.mp hj)]

structure Implements (r : Block) (u : Gaussian) (a : Poly s) (d p : ℕ) : Prop where
  length : r.fractional < 2^p
  packed : r.fractional * 2^s < 2^p
  table : ∀ j < 2^s, ‖r.entry j‖ ≤ 1/4
  short : ‖u.val (2^p)‖ ≤ 1/4
  centered : 1-eval a d = Inverse.recentered (2^p) (2^s-1) r.entry (t s p)
  error : ‖1-eval a d-r.loss s p u‖ ≤ 3/2^(2^p)
  small : (2:ℝ)^p*‖r.loss s p u‖ ≤ 1/2
  powers : ∀ m : ℕ, m ≤ 2^p → ‖1/(eval a d)^m - 1/(1-r.loss s p u)^m‖ ≤ 12*m/2^(2^p)

theorem build_correct {a : Poly s} (h : Ready p v a d) (hs : 2 ≤ s)
    (hw : width s d p * 2^s < 2^p) :
    Implements (build a d p).out (long s p).out a d p := by
  have hw' : denom s d p * 2^s < 2^p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by have := lower s d p;omega)) hw
  refine ⟨?_,hw',?_,long_small hs (by have := order h; omega),?_,?_,?_,?_⟩
  · change denom s d p < _
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hw'
  · intro j hj
    rw [entry_eq _ _ _ hj]
    exact normalized h hs j
  · rw [recenter]
    unfold Inverse.recentered
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at hj
    rw [entry_eq _ _ _ (mem_range.mp hj)]
  · rw [loss_eq]
    exact rounding_error h hs
  · rw [loss_eq]
    exact (endpoints h hs).2
  · intro m hm
    rw [loss_eq]
    exact inverse_error h hs hm

theorem inputs (v : ℕ) :
    ∃ K N : ℕ, ∀ {s d p : ℕ} {a : Poly s}, 2 ≤ s → N ≤ p → Ready p v a d →
      (build a d p).cost ≤ K*2^p ∧ Implements (build a d p).out (long s p).out a d p := by
  obtain ⟨N,hN⟩ := room v
  obtain ⟨K,hK⟩ := budget v
  exact ⟨K,N,fun hs hp h => ⟨hK h,build_correct h hs (hN hp h)⟩⟩

end UnitaryQFT.Preprocessing.Calibration.Recenter
