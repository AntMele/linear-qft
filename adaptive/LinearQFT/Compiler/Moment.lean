import LinearQFT.Compiler.Runtime

/-!
A bookkeeping inequality for adaptive composition. A branch of weight
w leaves potential v for later calls. The missing mass is charged at
unit cost, since a stopped branch need no longer be accurate.

For a fixed original outcome we index all its refined histories by I.
We can compose bounds separately for each such outcome, with no union
bound over the number of possible histories.
-/

noncomputable section
namespace LinearQFT.Compiler
open Finset

def credit (empty fuel : ℕ) := (5/4:ℝ)^empty / (5/4:ℝ)^fuel

theorem credit_pos (e t : ℕ) : 0 < credit e t := by unfold credit; positivity

theorem credit_start (e : ℕ) : 1 ≤ credit e 0 := by
  rw [credit,pow_zero,div_one]
  exact one_le_pow₀ (by norm_num)

theorem credit_fill (e t : ℕ) : credit e t = credit (e+1) (t+1) := by
  rw [credit,credit,pow_succ,pow_succ]
  field_simp

theorem credit_take (e t : ℕ) :
    (1+4) * credit (e+1) t / 2 ≤ 4 * credit e (t+1) := by
  have he : credit (e+1) t = 25/16 * credit e (t+1) := by
    rw [credit,credit,pow_succ,pow_succ]; field_simp; ring
  rw [he]
  linarith [credit_pos e (t+1)]

structure Moment {I : Type} [Fintype I] (w v : I → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i ≤ 1
  bound : 1 - ∑ i, w i + ∑ i, w i * v i ≤ a

namespace Moment

variable {I : Type} [Fintype I] {w v : I → ℝ} {a b : ℝ}

theorem mono (h : Moment w v a) (he : a ≤ b) : Moment w v b :=
  ⟨h.nonneg,h.total,h.bound.trans he⟩

theorem one (x : ℝ) : Moment (fun _ : Unit => 1) (fun _ => x) x := by
  constructor <;> simp

theorem missing (x : ℝ) : Moment (fun _ : Unit => 0) (fun _ => x) 1 := by
  constructor <;> simp

theorem loss (h : Moment w v a) (hv : ∀ i, 0 ≤ v i) : 1 - ∑ i, w i ≤ a :=
  le_trans (le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (hv i))) h.bound

theorem bind {J : I → Type} [∀ i, Fintype (J i)] {u z : ∀ i, J i → ℝ}
    (h : Moment w v a) (hx : ∀ i, Moment (u i) (z i) (b*v i)) (hb : 1 ≤ b) :
    Moment (fun p : Σ i, J i => w p.1 * u p.1 p.2)
      (fun p => z p.1 p.2) (b*a) := by
  constructor
  · intro p
    exact mul_nonneg (h.nonneg _) ((hx _).nonneg _)
  · rw [Fintype.sum_sigma]
    refine le_trans (sum_le_sum ?_) h.total
    intro i _
    change ∑ y, w i * u i y ≤ w i
    rw [← mul_sum]
    exact mul_le_of_le_one_right (h.nonneg i) (hx i).total
  · simp only [Fintype.sum_sigma, mul_assoc, ← mul_sum]
    have he := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hx i).bound (h.nonneg i))
    have hr (i : I) : w i * (b*v i) = b * (w i*v i) := by ring
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,hr,← mul_sum] at he
    have hu := mul_le_mul_of_nonneg_left h.bound (zero_le_one.trans hb)
    nlinarith only [he,hu,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.total)]

end Moment
end LinearQFT.Compiler
