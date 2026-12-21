import UnitaryQFT.Calibration.Conjugate
import UnitaryQFT.Classical.SeedAxes

/-! Recover the four coordinates from two embeddings and their
conjugates. Both embeddings stay in the unit disk through the
correlation, the cubic step and the final replacement on the axes. -/
namespace UnitaryQFT.Preprocessing.Exact
open scoped ComplexConjugate
open LinearQFT Finset

namespace Coeff
variable {x : Coeff} {d : ℕ}

private theorem pair_small (a b : ℤ)
    (h : ‖(a : ℂ) + b*Complex.I‖ ≤ 2^d) :
    |a| ≤ 2^d ∧ |b| ≤ 2^d := by
  have ha := (Complex.abs_re_le_norm _).trans h
  have hb := (Complex.abs_im_le_norm _).trans h
  simp at ha hb
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem Disk.small (h : x.Disk d) : x.Small d := by
  have hu : ‖x.val d + x.twist.val d‖ ≤ 2 :=
    (norm_add_le ..).trans ((add_le_add h.1 h.2).trans_eq (by norm_num))
  have hv : ‖x.val d - x.twist.val d‖ ≤ 2 :=
    (norm_sub_le ..).trans ((add_le_add h.1 h.2).trans_eq (by norm_num))
  have u : x.val d + x.twist.val d = 2 * (x.a + x.c*Complex.I) / 2^d := by
    simp only [val,twist,Int.cast_neg,←square]
    ring
  have v : x.val d - x.twist.val d = 2 * ζ * (x.b + x.d*Complex.I) / 2^d := by
    simp only [val,twist,Int.cast_neg,←square]
    ring
  rw [u,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)] at hu
  rw [v,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,unit,mul_one,
    div_le_iff₀ (by positivity)] at hv
  obtain ⟨ha,hc⟩ := pair_small (d:=d) x.a x.c (by linarith)
  obtain ⟨hb,hd⟩ := pair_small (d:=d) x.b x.d (by linarith)
  exact ⟨ha,hb,hc,hd⟩

theorem twist_total {ι : Type} (S : Finset ι) (f : ι → Coeff) :
    (total S f).twist = total S (fun t => (f t).twist) := by
  simp [total,twist]

end Coeff

private theorem cubic {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z*(3-z*conj z)/2‖ ≤ 1 := by
  have hc : 3-z*conj z = ((3-‖z‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hz := norm_nonneg z
  rw [hc,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith),Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg (1-‖z‖)) (show 0 ≤ 2+‖z‖ by positivity)]

variable {s d : ℕ} {A : Data s}
private theorem update_unit (h : ∀ x y, ‖(A x y).val d‖ ≤ 1) (x y : Word s) :
    ‖(update A d x y).val (nextDen s d)‖ ≤ 1 := by
  rw [update_correct]
  apply cubic
  change ‖(∑ t, (A (x+t) y).val d * conj ((A t y).val d)) / (2:ℂ)^s‖ ≤ 1
  rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
  · intro t _
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (h _ _) (norm_nonneg _) (h _ _)
  · simp [Word,ZMod.card]

def Stable (A : Data s) (d : ℕ) := ∀ x y, (A x y).Disk d

theorem Stable.step (h : Stable A d) : Stable (update A d) (nextDen s d) := by
  intro x y
  refine ⟨update_unit (fun u v => (h u v).1) x y,?_⟩
  have e : (update A d x y).twist = update (fun i j => (A i j).twist) d x y := by
    simp only [update,numerator,Coeff.twist_times,Coeff.twist_add,Coeff.twist_neg,
      Coeff.twist_scale,Coeff.twist_three,Coeff.twist_total,Coeff.twist_reflect]
  rw [e]
  exact update_unit (fun u v => (h u v).2) x y

theorem Stable.iteration (h : Stable A d) (j : ℕ) :
    Stable (iterate A d j).1 (iterate A d j).2 := by
  induction j with
  | zero => simpa [iterate,cache_eq] using h
  | succ j ih => simpa [iterate,cache_eq] using ih.step

theorem Stable.axes (h : Stable A d) : Stable (Seed.axisCell A d) d := by
  intro x y
  unfold Seed.axisCell
  split
  · have he : (Coeff.one.scale d).val d = 1 := by
      simpa only [zero_add,Coeff.val_one] using Coeff.val_scale Coeff.one 0 d
    simp [Coeff.Disk,Coeff.twist_scale,Coeff.twist_one,he]
  · exact h x y

theorem stable_finish {n : ℕ} (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    let R := Seed.finish C p gs j
    Stable R.out.1 R.out.2 := by
  simp only [Seed.finish_out, Seed.generate_out, Seed.tabulate]
  apply Stable.axes
  apply Stable.iteration
  exact fun _ _ => Seed.disk _ _ _

end UnitaryQFT.Preprocessing.Exact
