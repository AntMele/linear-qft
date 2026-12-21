import UnitaryQFT.Product.TransferTone

/-! Appendix G.4. A deterministic covering by dyadic active positions
and a set of additional positions with a bounded exponential moment. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic
open scoped Real ComplexConjugate Classical
variable {M p D c : ℕ} [NeZero M]

def extra (D : ℕ) (u : Word (2*p)) (c : ℕ) (b : ℤ) (v : ZMod M) :=
  univ.filter (fun j : Fin p => 1 ≤ (D:ℝ) *
    ‖ZMod.stdAddChar (2^j.val*v) - tone M u c b (2^j.val)‖)

theorem power_sum (p : ℕ) :
    ∑ j : Fin p, (3/2:ℝ)^(p-j.val)*2^j.val ≤ 3*2^p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (3/2:ℝ)^(p-j)*2^j)]
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [sum_range_succ,Nat.add_sub_cancel_left,pow_one,pow_succ (2:ℝ) p]
    have he : ∑ j ∈ range p, (3/2:ℝ)^(p+1-j)*2^j =
        3/2 * ∑ j ∈ range p, (3/2:ℝ)^(p-j)*2^j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show p+1-j = p-j+1 by omega,pow_succ]
      ring
    rw [he]
    linarith

theorem exp_bound (E : Finset (Fin p)) (f : Fin p → ℝ)
    (hf : ∀ j, 0 ≤ f j) (he : ∀ j ∈ E, 1 ≤ f j) :
    (3/2:ℝ)^E.card ≤ 1 + ∑ j, (3/2:ℝ)^(p-j.val)*f j := by
  have hn : ∀ j, 0 ≤ (3/2:ℝ)^(p-(j : Fin p).val) * f j :=
    fun j => mul_nonneg (by positivity) (hf j)
  rcases E.eq_empty_or_nonempty with h|h
  · simpa [h] using (sum_nonneg (s:=univ) (fun j _ => hn j))
  let j := E.min' h
  have hj : E.card ≤ p-j.val := by
    refine le_trans (b := (range (p-j.val)).card) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun i : Fin p => i.val - j.val)
    · intro i hi
      have : j.val ≤ i.val := Finset.min'_le _ _ hi
      change i.val - j.val ∈ range (p-j.val)
      rw [mem_range]
      omega
    · intro i hi l hl heq
      have : j.val ≤ i.val := Finset.min'_le _ _ hi
      have hx : j.val ≤ l.val := Finset.min'_le _ _ hl
      change i.val - j.val = l.val - j.val at heq
      apply Fin.ext
      omega
  calc
    _ ≤ (3/2:ℝ)^(p-j.val)*f j := (pow_le_pow_right₀ (by norm_num) hj).trans
      (le_mul_of_one_le_right (by positivity) (he j (min'_mem _ _)))
    _ ≤ ∑ j, (3/2:ℝ)^(p-j.val)*f j := single_le_sum (fun j _ => hn j) (mem_univ j)
    _ ≤ _ := le_add_of_nonneg_left (by norm_num)

theorem moment (hp : M+1 = 2^p) (hw : 2 ≤ M)
    (u : Word (2*p)) (b : ℤ) :
    ∑ v, prob (signal M u c b) v * (3/2:ℝ)^(extra D u c b v).card ≤
    1+24*(D:ℝ)^2 := by
  let f := signal M u c b
  let g (j : Fin p) (v : ZMod M) :=
    ‖ZMod.stdAddChar (2^j.val*v) - tone M u c b (2^j.val)‖^2
  let a (j : Fin p) := (3/2:ℝ)^(p-j.val)
  have he (v : ZMod M) : (3/2:ℝ)^(extra D u c b v).card ≤
      1+∑ j, a j*((D:ℝ)^2*g j v) := by
    refine exp_bound _ _ (by intro j; unfold g; positivity) (fun j hj => ?_)
    unfold g
    rw [← mul_pow]
    exact one_le_pow₀ (mem_filter.mp hj).2
  have hj (j : Fin p) : 2^j.val < M := by
    have h : 2^(j.val+1) ≤ 2^p := Nat.pow_le_pow_right (by decide) j.isLt
    rw [pow_succ] at h
    omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ ∑ v, (prob f v + ∑ j, a j*D^2*(prob f v*g j v)) := by
      refine sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (he v) (prob_nonneg f v)).trans_eq ?_
      rw [mul_add,mul_one,mul_sum]
      congr 1
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = 1+∑ j, a j*D^2*(∑ v, prob f v*g j v) := by
      rw [sum_add_distrib,prob_total (f:=f) (fun _ => tone_unit ..),sum_comm]
      simp_rw [mul_sum]
    _ ≤ 1+∑ j, a j*D^2*(4*(2:ℝ)^j.val/M) := by
      refine add_le_add le_rfl ?_
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (tone_error u b j.val (hj j)) (by unfold a; positivity)
    _ = 1+(4*(D:ℝ)^2/M)*∑ j, a j*2^j.val := by
      rw [mul_sum]
      congr 1
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ ≤ 1+(4*(D:ℝ)^2/M)*(3*(2:ℝ)^p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (power_sum p) (by positivity))
    _ ≤ _ := by
      have hh : (2:ℝ)^p ≤ 2*M := by exact_mod_cast (show 2^p ≤ 2*M by omega)
      have := mul_le_mul_of_nonneg_left hh (sq_nonneg (D:ℝ))
      field_simp
      linarith

end UnitaryQFT.Product.Transfer
