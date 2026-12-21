import UnitaryQFT.Calibration.Horner
import UnitaryQFT.Calibration.Cutoffs

/-! The three dyadic cutoffs use integer divisions. Their numerators
come from the real and imaginary parts of the simulated overlap. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Cuts

def index (m : ℕ) (x y : ℤ) := (2^m*x).toNat / y.toNat

theorem floor_cast (x : ℤ) : ⌊(x:ℝ)⌋₊ = x.toNat := by
  by_cases h : 0 ≤ x
  · have hx : (x:ℝ) = x.toNat := by exact_mod_cast (Int.toNat_of_nonneg h).symm
    rw [hx,Nat.floor_natCast]
  rw [Nat.floor_of_nonpos (by exact_mod_cast le_of_not_ge h : (x:ℝ) ≤ 0)]
  omega

theorem index_eq (m : ℕ) (x y : ℤ) (hy : 0 < y) :
    index m x y = ⌊((2^m:ℕ):ℝ)*((x:ℝ)/y)⌋₊ := by
  have hh : (y:ℝ) = y.toNat := by exact_mod_cast (Int.toNat_of_nonneg hy.le).symm
  rw [index,←floor_cast,←Nat.floor_div_natCast,←hh,←mul_div_assoc]
  push_cast
  rfl

def fromFraction (m : ℕ) (x y d : ℤ) : Cuts :=
  ⟨index m (d-|y|+x) (2*d),index m (d-|y|) d,index m (2*d-|y|+y) (2*d)⟩

noncomputable def target (x y d : ℤ) : ℂ := (Gaussian.mk x y).num / (d:ℂ)

theorem fraction_eq (m : ℕ) (x y d : ℤ) (hd : 0 < d) :
    let N := ((2^m : ℕ):ℝ)
    let w := target x y d
    fromFraction m x y d = ⟨⌊N * cutA w⌋₊,⌊N * cutB w⌋₊,⌊N * cutC w⌋₊⟩ := by
  have hr : (target x y d).re = (x:ℝ)/d := by
    rw [target,←Complex.ofReal_intCast,Complex.div_ofReal_re,Gaussian.num_re]
  have hi : (target x y d).im = (y:ℝ)/d := by
    rw [target,←Complex.ofReal_intCast,Complex.div_ofReal_im,Gaussian.num_im]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  simp only [fromFraction,index_eq _ _ _ hd,index_eq _ _ _ (by omega : (0:ℤ) < 2*d),
    cutA,cutB,cutC,hr,hi,abs_div,abs_of_pos hp,Int.cast_add,Int.cast_sub,Int.cast_abs,
    Int.cast_mul,Int.cast_ofNat]
  congr 3 <;> field_simp
  ring

theorem round_valid {w : ℂ} (hw : |w.re| + |w.im| ≤ 1) (m : ℕ) :
    let N := ((2^m : ℕ):ℝ)
    Valid ⟨⌊N * cutA w⌋₊,⌊N * cutB w⌋₊,⌊N * cutC w⌋₊⟩ m := by
  intro N
  have h₀ : cutA w ≤ cutB w := by unfold cutA cutB; linarith [le_abs_self w.re]
  have h₁ : cutB w ≤ cutC w := by unfold cutB cutC; linarith [neg_le_abs w.im]
  have h₂ : cutC w ≤ 1 := by unfold cutC; linarith [le_abs_self w.im]
  have mono {x y : ℝ} (h : x ≤ y) : ⌊N * x⌋₊ ≤ ⌊N * y⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact ⟨mono h₀,mono h₁,by simpa only [N,mul_one,Nat.floor_natCast] using mono h₂⟩

def compute (z : Gaussian) (d m : ℕ) :=
  fromFraction m (z.re*2^d) (-z.im*2^d) (2*z.normSq)

noncomputable def aim (z : Gaussian) (d : ℕ) :=
  target (z.re*2^d) (-z.im*2^d) (2*z.normSq)

theorem norm_pos {z : Gaussian} (h : z.val d ≠ 0) : 0 < 2*z.normSq := by
  have hn : 0 < (z.normSq:ℝ) := by
    rw [←Gaussian.norm_sq]
    have hz : z.num ≠ 0 := by intro he; simp [Gaussian.val,he] at h
    positivity
  exact mul_pos (by decide) (by exact_mod_cast hn)

theorem inverse {z : Gaussian} (h : z.val d ≠ 0) :
    aim z d * z.val d = (2:ℂ)⁻¹ := by
  have hc : (Gaussian.mk (z.re*2^d) (-z.im*2^d)).num = conj z.num * 2^d := by
    simp [Gaussian.num]
    ring
  have hh : (z.normSq:ℂ) ≠ 0 := by
    have := norm_pos h
    exact_mod_cast (by omega : z.normSq ≠ 0)
  rw [aim,target,hc,Gaussian.val,div_mul_div_comm,show conj z.num*2^d*z.num =
    (z.num * conj z.num)*2^d by ring,Complex.mul_conj,Complex.normSq_eq_norm_sq,Gaussian.norm_sq]
  push_cast
  field_simp

end Cuts
end UnitaryQFT.Preprocessing.Calibration
