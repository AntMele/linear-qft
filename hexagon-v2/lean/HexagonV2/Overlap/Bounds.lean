import HexagonV2.Overlap.Erase

/-!
# Small phases and the retained scalar

For M = L⁸, the chosen window W = L⁷ gives the tail bound 1/(4 L⁵).
The scalar bound below needs only g ≤ L⁵.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

variable {W : ℕ}

def allowed (W : ℕ) (d : Words M g) := ∀ i, (d i).val < W

instance (W : ℕ) (d : Words M g) : Decidable (allowed W d) := by
  unfold allowed; infer_instance

theorem residual_term (a : Source M g) (z : Middle M g) (i : Fin g)
    (hd : (a.2 i).val < W) (hk : |signed (high z i)| < (W:ℤ)) :
    |residualAt a z i| ≤ 2*(W:ℝ)/M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have h₁ : (a.2 i).val + 1 ≤ (W:ℝ) := by exact_mod_cast hd
  have h₂ : |(signed (high z i):ℝ)| ≤ W := by exact_mod_cast hk.le
  have h₃ : ((low z i.succ).val:ℝ) ≤ M := by exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨hl,hu⟩ := beta_mem a.1 i
  have h₄ : |beta a.1 i - (a.2 i).val| ≤ W := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (a.2 i).val]
  rw [residualAt]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos hm,abs_of_pos (pow_pos hm 2),
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (M:ℝ)*W/M^2 + W*1/(M:ℝ) := by gcongr
    _ = _ := by field_simp; ring

theorem residual_bound (a b : Source M g)
    (hd : allowed W a.2) (hk : valid W b.2) :
    |residual a b| ≤ g * (2*(W:ℝ)/M) := by
  obtain ⟨z,rfl⟩ := (output M g).surjective b
  rw [residual,Equiv.symm_apply_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => residual_term a z i (hd i) (hk i))

def scalar (M g W : ℕ) [NeZero M] : ℝ := 7/8 * (retained M W)^g

theorem scalar_mem (hp : 0 < W) (hw : W ≤ M)
    (h : g * ((M:ℝ)^2/(4*W^3)) ≤ 1/4) :
    scalar M g W ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := retained_mem hp hw
  have hi := one_add_mul_le_pow (show (-2:ℝ) ≤ retained M W - 1 by linarith) g
  rw [show 1+(retained M W-1) = retained M W by ring] at hi
  have he : g * (1-retained M W) ≤ 1/4 := by
    rw [show 1-retained M W = loss M W by linarith [retained_loss hp hw]]
    exact (mul_le_mul_of_nonneg_left (loss_bound hp hw) (Nat.cast_nonneg g)).trans h
  unfold scalar
  constructor
  · linarith
  · linarith [pow_le_one₀ h₁ h₂ (n:=g)]

theorem eighths (L g : ℕ) [NeZero L] (hg : g ≤ L^5) :
    scalar (L^8) g (L^7) ∈ Set.Icc (1/2:ℝ) 1 := by
  have hl := NeZero.pos L
  have hr : 0 < (L:ℝ) := by exact_mod_cast hl
  apply scalar_mem (pow_pos hl _) (Nat.pow_le_pow_right hl (by decide))
  push_cast
  have hu : (g:ℝ) ≤ L^5 := by exact_mod_cast hg
  calc
    _ ≤ (L:ℝ)^5 * (((L:ℝ)^8)^2 / (4*((L:ℝ)^7)^3)) := by gcongr
    _ = _ := by field_simp

end HexagonV2.Overlap
