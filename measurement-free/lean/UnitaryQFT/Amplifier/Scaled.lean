import UnitaryQFT.Amplifier.Tensor

/-! The calibration is on its own register. All temporary digits return to zero before the unprepared component is projected away. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open scoped Matrix.Norms.L2Operator
variable {n w v : ℕ}

theorem reindexed (n w v : ℕ) (gs : List (Gate (n+w+v))) (x y : Word n) :
    run (regroup n w v gs) (line (w+v) x) (line (w+v) y) =
      run gs (pad v (line w x)) (pad v (line w y)) := by
  let e := finCongr (Nat.add_assoc n w v)
  let a : State (n+w+v) ≃ State (n+(w+v)) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hf : OnWires e.toEmbedding a := by
    constructor
    · intro x i
      change x (e.symm (e i)) = x i
      rw [e.symm_apply_apply]
    · intro x y i hi
      exact False.elim (hi (e.symm i) (e.apply_symm_apply _))
  have he (x : Word n) : a (pad v (line w x)) = line (w+v) x := by
    rw [←both_zero]
    funext j
    exact clean x _ _ (e.symm j)
  have hh := congrArg (fun M => M (a (pad v (line w x))) (pad v (line w y))) (hf.list gs)
  dsimp only at hh
  rw [move_col,move_perm,perm_mul,Equiv.symm_apply_apply] at hh
  rw [←he x,←he y]
  exact hh

def scaled (n w m : ℕ) (gs : List (Gate (n+w))) :=
  regroup n w (space m) (productList gs (scaleList m))

theorem scaled_size (n w m : ℕ) (gs : List (Gate (n+w))) :
    (scaled n w m gs).length ≤ gs.length+448*m+64 := by
  simp only [scaled,regroup,productList,more,List.length_map,List.length_append]
  have := scale_size m
  omega

noncomputable def block (n w : ℕ) (gs : List (Gate (n+w))) :=
  zeroBlock (init (Word n) 0) (unit n w gs)

theorem block_entry (gs : List (Gate (n+w))) (x y : Word n) :
    block n w gs x y = run gs (line w x) (line w y) := by
  rw [block,read_block,unit,whole_apply,both_zero,both_zero]

theorem scaled_block (gs : List (Gate (n+w))) (m : ℕ) :
    block n (w+space m) (scaled n w m gs) = scaleUnit m 0 0 • block n w gs := by
  ext i j
  rw [block_entry,scaled,reindexed,product_entry,scalar_entry,smul_apply,block_entry]
  rfl

theorem scaled_half (gs : List (Gate (n+w))) {m k : ℕ} {F : Sq (Word n)}
    (hk : k ≤ m) (h : ‖block n w gs - targetScale • F‖ ≤ 1 / (2:ℝ)^k) :
    ‖block n (w+space m) (scaled n w m gs) - (2:ℂ)⁻¹ • F‖ ≤ 3 / (2:ℝ)^k := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((factor:ℂ) • block n w gs) _).trans ?_
  have h₁ : ‖block n (w+space m) (scaled n w m gs) - (factor:ℂ) • block n w gs‖ ≤
      2 / (2:ℝ)^k := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (by positivity : 0 < (2:ℝ)^k) (pow_le_pow_right₀ (by norm_num) hk))
    rw [scaled_block,←sub_smul,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (zeroBlock_contract (init_iso _) (unit_iso gs))).trans (scale_close m)
  rw [←factor_exact,MulAction.mul_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (norm_nonneg _) factor_small).trans h)).trans_eq
    (by ring)

end UnitaryQFT.Preprocessing.Amplifier
