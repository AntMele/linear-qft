import LinearQFT.Compiler.Basis
import LinearQFT.Circuit.Modular

/-! The measurement-free QFT uses a threshold to approximate a real scalar
in [-1, 1]. We assign sign +1 to the first m of the 2^w basis states and
sign -1 to the rest, so their average is 2m / 2^w - 1. We implement the
comparison with a carry bit and bound the error from rounding m. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {g : ℕ}

namespace Sign
variable {w : ℕ}

def joinHigh (w : ℕ) : Word w × Bool ≃ Word (1+w) :=
  ((Equiv.prodComm _ _).trans (oneBit.symm.prodCongr (Equiv.refl _))).trans (joinEquiv 1 w)

theorem joinHigh_wire (w : ℕ) : Wiring (joinHigh w) :=
  ((Wiring.comm _ _).trans (oneBit_wire.symm.prod (Wiring.refl _))).trans (Wiring.join _ _)

theorem joined (x : Word w) (b : Bool) :
    (joinHigh w (x,b)).val = b.toNat * 2^w + x.val := by simp [joinHigh]

def add (m : ℕ) (u : Word w × Bool) :=
  (joinHigh w).symm (joinHigh w u + ((2^w-m:ℕ) : Word (1+w)))

theorem add_cost (w m : ℕ) :
    Reversible 3 (add (w := w) m) (45*(1+w)+1) (1+w+1) :=
  (add_constant le_rfl _).view (joinHigh_wire w)

theorem add_bit (m : ℕ) (hm : m ≤ 2^w) (x : Word w) :
    (add m (x,false)).2 = decide (m ≤ x.val) := by
  have hh : (joinHigh w (add m (x,false))).val = x.val + (2^w-m) := by
    have hu := ZMod.val_lt x
    have he : x.val+(2^w-m) < 2^(1+w) := by rw [pow_add,pow_one]; omega
    rw [add,Equiv.apply_symm_apply]
    have hj : joinHigh w (x,false) = (x.val : Word (1+w)) := by
      rw [← ZMod.natCast_zmod_val (joinHigh w (x,false)),joined]
      simp
    rw [hj,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt he]
  generalize he : add m (x,false) = z at hh
  rw [joined z.1 z.2] at hh
  have hz := ZMod.val_lt z.1
  cases h : z.2 <;> rw [h] at hh <;> simp only [Bool.toNat_false,Bool.toNat_true,
    zero_mul,one_mul] at hh <;> simp <;> omega

theorem clean {f : A × B → ℂ} {a : ℕ} (h : Phase 3 f g a) :
    Phase 3 (fun x => f (x,zeros B)) (g+width B) (a+width B) := by
  apply Gates.clean h.gate
  ext ⟨i,j⟩ k
  rw [diagonal_mul,mul_diagonal]
  by_cases he : i = k ∧ j = zeros B
  · obtain ⟨rfl,rfl⟩ := he
    simp [zeroIn,appendKet]
  · have hh : zeroIn A B (i,j) k = 0 := by
      by_cases hi : i = k <;> simp_all [zeroIn,appendKet]
    rw [hh,mul_zero,zero_mul]

def flip (m : ℕ) (j : Word w) : ℂ := if j.val < m then 1 else -1

theorem quarter : χ (1 : Word 2) = Complex.I := by
  have h := χ_nat 2 1
  norm_num [turn,show 2 * Real.pi * (1/(2:ℝ)^2) = Real.pi/2 by ring] at h
  rw [h,show 2 * Real.pi * (1/(4:ℝ)) = Real.pi/2 by ring,LinearQFT.phase,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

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

end Sign

end LinearQFT.Compiler
