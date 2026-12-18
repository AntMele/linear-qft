import LinearQFT.Compiler.Select

/-! The herald has probability at least 1/16. Normalizing increases the vector error by at most four. -/

noncomputable section
namespace LinearQFT.Compiler
open Matrix Finset

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {F G : Process A B} {d : ℝ}

namespace Sign
variable {w : ℕ} {c : ℂ}

theorem raw_error (w : ℕ) (hc : ‖c‖ = 1) :
    len (raw w c - (1/2:ℂ) • cat c) ≤ 2/(2:ℝ)^w := by
  have he (x : Bool) : ‖(raw w c - (1/2:ℂ) • cat c) x‖ ^ 2 ≤
      (1/2:ℝ) * (2/2^w)^2 := by
    have hu : ‖amp c x‖ = 1 := by unfold amp; split <;> simp [hc]
    have hx := approx_error w hu
    change ‖1/2*sc 1*approx w (amp c x) - 1/2*(sc 1*amp c x)‖ ^ 2 ≤ _
    rw [← mul_assoc,← mul_sub,norm_mul,norm_mul,mul_pow,mul_pow,norm_sc_sq]
    rw [norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ ((1:ℝ)/2)^2*(2^1)⁻¹*(4/2^w)^2 := by gcongr
      _ = _ := by ring
  apply (sq_le_sq₀ (len_nonneg _) (by positivity)).mp
  rw [len_sq,Fintype.sum_bool]
  exact (add_le_add (he true) (he false)).trans_eq (by ring)

theorem reverse_len (x y : Ket A) : |len x - len y| ≤ len (x-y) := by
  simp only [len,WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem raw_reverse (w : ℕ) (hc : ‖c‖ = 1) :
    |len (raw w c) - 1/2| ≤ 2/(2:ℝ)^w := by
  have h := (reverse_len _ _).trans (raw_error w hc)
  norm_num [len_smul,cat_len _ hc] at h
  exact h

theorem raw_lower (hw : 3 ≤ w) (hc : ‖c‖ = 1) :
    1/4 ≤ len (raw w c) := by
  have h : 2/(2:ℝ)^w ≤ 1/4 := by
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw)).trans (by norm_num)
  linarith [(abs_le.mp (raw_reverse w hc)).1]

def normalized (w : ℕ) (c : ℂ) := (len (raw w c) : ℂ)⁻¹ • raw w c

theorem normalize (hw : 3 ≤ w) (hc : ‖c‖ = 1) :
    len (normalized w c) = 1 ∧
    raw w c = (len (raw w c) : ℂ) • normalized w c := by
  have hp : 0 < len (raw w c) := by linarith [raw_lower hw hc]
  constructor
  · rw [normalized,len_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  · rw [normalized, smul_smul,mul_inv_cancel₀ (by exact_mod_cast hp.ne'),one_smul]

theorem normalized_error (hw : 3 ≤ w) (hc : ‖c‖ = 1) :
    len (normalized w c - cat c) ≤ 8/(2:ℝ)^w := by
  obtain ⟨hu,he⟩ := normalize hw hc
  have hb : len ((1/2:ℂ) • normalized w c - raw w c) ≤ 2/(2:ℝ)^w := by
    rw [he,← sub_smul,len_smul,hu,mul_one,norm_sub_rev]
    simpa using (show ‖((len (raw w c) - 1/2:ℝ) : ℂ)‖ ≤ 2/(2:ℝ)^w by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact raw_reverse w hc)
  have he' := (len_sub_triangle _ _ _).trans (add_le_add hb (raw_error w hc))
  rw [← smul_sub,len_smul] at he'
  norm_num at he'
  calc
    _ = 2 * (1/2 * len (normalized w c - cat c)) := by ring
    _ ≤ 2 * (2/2^w + 2/2^w) := by gcongr
    _ = _ := by ring

end Sign

end LinearQFT.Compiler
