import LinearQFT.Compiler.Retry

/-! Error on the entire channel, including all failed trials and an arbitrary reference. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

omit [DecidableEq X] in
theorem scaled_error {J L M : Process X Y} {a d : ℝ} (ha : 0 ≤ a)
    (he : ∀ X, J.act X - L.act X = (a:ℂ) • (M.act X - L.act X))
    (h : M.DiamondLE L d) : J.DiamondLE L (a*d) := by
  intro R _ _ U hu
  have hh : (J.withRef R).act U - (L.withRef R).act U =
      (a:ℂ) • ((M.withRef R).act U - (L.withRef R).act U) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have H := congrFun (congrFun (he (slice U r s)) i) j
    simp only [Matrix.sub_apply,Matrix.smul_apply] at H ⊢
    rw [← Process.act_slice,← Process.act_slice,← Process.act_slice] at H
    exact H
  rw [hh]
  exact (h R U hu).smul ha

theorem append_error {x y : Ket Y} {d : ℝ} (hx : len x = 1) (hy : len y = 1)
    (he : len (x-y) ≤ d) :
    (Process.single (appendKet X x)).DiamondLE (Process.single (appendKet X y)) (2*d) := by
  apply Process.DiamondLE.unitaries (append_iso hx) (append_iso hy) _ ((len_nonneg _).trans he)
  intro v
  have hh : (appendKet X x - appendKet X y) *ᵥ v = pairKet v (x-y) := by
    rw [sub_mulVec,append_product,append_product]
    funext ⟨i,j⟩
    simp [pairKet,mul_sub]
  rw [hh,pair_len,mul_comm]
  exact mul_le_mul_of_nonneg_right he (len_nonneg v)
end

variable {v : Ket (B × C)} {y : Ket B} {z : C}

omit [Reg C] in
theorem retry_error (hv : len v = 1) (hy : len y = 1)
    (he : piece v z = (len (piece v z):ℂ) • y) (t : ℕ) :
    (retry A v z t).DiamondLE (Process.single (appendKet A y)) ((1-prob v z)^t*2) := by
  induction t with
  | zero =>
    rw [pow_zero,one_mul,retry]
    intro R _ _ X hx
    have ha := ((Process.TP.single (zeroIn_iso (A := A) (B := B))).withRef R).contract hx
    have hb := ((Process.TP.single (append_iso (A := A) hy)).withRef R).contract hx
    simpa only [one_add_one_eq_two] using ha.sub hb
  | succ t ih =>
    rw [retry,pow_succ',mul_assoc]
    exact scaled_error (sub_nonneg.mpr (prob_le hv z)) (retry_step hv he _) ih

theorem success_tail {p : ℝ} (hp : 1/16 ≤ p) (hu : p ≤ 1) (w : ℕ) :
    (1-p)^(16*w)*2 ≤ 2/(2:ℝ)^w := by
  have hb : (1-p)^16 ≤ (2:ℝ)⁻¹ := by
    have h : 1-p ≤ 15/16 := by linarith
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hu) h 16).trans (by norm_num)
  rw [pow_mul,mul_comm,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr hu) _) hb w) (by positivity)

end LinearQFT.Compiler
