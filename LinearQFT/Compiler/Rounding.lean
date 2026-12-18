import LinearQFT.Compiler.Table

/-! Approximate the real and imaginary parts of a phase by averages of binary signs. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Sign
variable {w : ℕ}

theorem count (m : ℕ) (hm : m ≤ 2^w) :
    (univ.filter (fun j : Word w => j.val < m)).card = m := by
  let s := univ.filter (fun j : Word w => j.val < m)
  have he : s.image ZMod.val = range m := by
    ext j
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hj
      have hh : (j : Word w).val = j := by
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hj.trans_le hm)]
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hh.symm ▸ hj⟩,hh⟩
  rw [← card_image_of_injective s (ZMod.val_injective _),he,card_range]

def estimate (w m : ℕ) : ℝ := 2*m/(2:ℝ)^w-1

theorem flip_sum {m : ℕ} (hm : m ≤ 2^w) :
    (∑ j : Word w, flip m j) = 2^w * (estimate w m:ℂ) := by
  have he (j : Word w) : flip m j = (if j.val < m then 2 else (0:ℂ)) - 1 := by
    unfold flip
    split <;> norm_num
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,count m hm,card_univ,
    card_word,nsmul_eq_mul,estimate]
  push_cast
  field_simp

def round (w : ℕ) (x : ℝ) := ⌊(x+1)*(2:ℝ)^w/2⌋₊

theorem rounded {x : ℝ} (hx : |x| ≤ 1) (w : ℕ) :
    round w x ≤ 2^w ∧ |estimate w (round w x) - x| ≤ 2/(2:ℝ)^w := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₀ : 0 ≤ x+1 := by linarith
  have ha : (round w x:ℝ) ≤ (x+1)*(2:ℝ)^w/2 := Nat.floor_le (by positivity)
  have hb : (x+1)*(2:ℝ)^w/2 < round w x + 1 := Nat.lt_floor_add_one _
  constructor
  · have hh : (round w x:ℝ) ≤ 2^w := by nlinarith [show 0 < (2:ℝ)^w by positivity]
    exact_mod_cast hh
  · rw [estimate,abs_le]
    constructor <;> field_simp <;> linarith

def parts (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

theorem parts_le {z : ℂ} (h : ‖z‖ = 1) (b : Bool) : |parts z b| ≤ 1 := by
  rw [← h]
  cases b
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

def table (w : ℕ) (c : ℂ) (a : Cell) := round w (parts (amp c a.1) a.2)

theorem table_le (w : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (a : Cell) :
    table w c a ≤ 2^w :=
  (rounded (parts_le (by unfold amp; split <;> simp [hc] : ‖amp c a.1‖ = 1) _) w).1

def approx (w : ℕ) (z : ℂ) :=
  (estimate w (round w z.re) : ℂ) + (estimate w (round w z.im) : ℂ) * Complex.I

theorem approx_error (w : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖approx w z - z‖ ≤ 4 / (2:ℝ)^w := by
  have he : approx w z - z =
      ((estimate w (round w z.re)-z.re:ℝ):ℂ) +
        ((estimate w (round w z.im)-z.im:ℝ):ℂ)*Complex.I := by
    simp [approx,sub_mul,← add_sub_add_comm,Complex.re_add_im]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (rounded (parts_le hz false) w).2 (rounded (parts_le hz true) w).2).trans_eq
    (by ring)

end Sign

end LinearQFT.Compiler
