import HexagonV2.Overlap.Circuit

/-!
# Preparing the offsets

An offset is uniform on the first W residues. Its Fourier transform
has a geometric-sum amplitude, including the normalization of both
the input vector and the Fourier matrix.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

open Matrix

variable {W : ℕ}

def window (M W : ℕ) : Op Unit (ZMod M) :=
  of fun u _ => if u.val < W then scale W else 0

def transformed (M W : ℕ) [NeZero M] := fourier M * window M W

theorem window_sum {E : Type} [AddCommMonoid E] (hw : W ≤ M) (f : ZMod M → E) :
    (∑ u, if u.val < W then f u else 0) = ∑ n ∈ range W, f n := by
  rw [← sum_filter]
  refine sum_bij' (fun a _ => a.val) (fun n _ => ↑n)
    (fun _ h => mem_range.mpr (mem_filter.mp h).2) ?_
    (fun a _ => ZMod.natCast_zmod_val a) ?_ ?_
  · intro n hn
    have hu := mem_range.mp hn
    exact mem_filter.mpr ⟨mem_univ _,(ZMod.val_cast_of_lt (hu.trans_le hw)).trans_lt hu⟩
  · exact fun _ h => ZMod.val_cast_of_lt ((mem_range.mp h).trans_le hw)
  · intro a _; rw [ZMod.natCast_zmod_val]

theorem window_gram (hp : 0 < W) (hw : W ≤ M) :
    (window M W)ᴴ * window M W = 1 := by
  ext i j
  have he (u : ZMod M) :
      conj (window M W u i) * window M W u j = if u.val < W then (W:ℂ)⁻¹ else 0 := by
    by_cases h : u.val < W <;> simp [window,h,scale_sq]
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,he]
  rw [window_sum hw (fun _ => (W:ℂ)⁻¹)]
  have hw' : (W:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp [hw']

theorem normalized (hp : 0 < W) (hw : W ≤ M) :
    ∑ k, ‖transformed M W k ()‖^2 = (1:ℝ) := by
  have h := (fourier_iso M).mul (isIso_gram _ (window_gram hp hw))
  have he := congrArg (fun A : Sq Unit => A () ()) h.gram
  apply Complex.ofReal_injective
  simpa only [transformed,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.conj_mul',
    Matrix.one_apply,if_true] using he

def geom (W : ℕ) (k : ZMod M) : ℂ :=
  ∑ j ∈ range W, turn ((k.val:ℝ)/M)^j

theorem transformed_eq (hw : W ≤ M) (k : ZMod M) :
    transformed M W k () = scale M * scale W * geom W k := by
  have hc (j : ℕ) :
      ZMod.stdAddChar ((j:ZMod M)*k) = turn ((k.val:ℝ)/M)^j := by
    have h := character (M:=M) (j:ℤ) (k.val:ℤ)
    rw [← turn_pow,← mul_div_assoc]
    simpa using h
  have he (u : ZMod M) : fourier M k u * window M W u () =
      if u.val < W then fourier M k u * scale W else 0 := by
    simp [window]
  rw [transformed,Matrix.mul_apply,geom,mul_sum]
  simp_rw [he]
  rw [window_sum hw]
  apply sum_congr rfl
  intro i _
  rw [fourier,of_apply,hc]; ring

theorem probability (hw : W ≤ M) (k : ZMod M) :
    ‖transformed M W k ()‖^2 = ‖geom W k‖^2 / (M*W:ℝ) := by
  rw [transformed_eq hw,norm_mul,norm_mul,mul_pow,mul_pow,norm_scale,norm_scale,
      div_eq_mul_inv,mul_inv]
  ring

end HexagonV2.Overlap
