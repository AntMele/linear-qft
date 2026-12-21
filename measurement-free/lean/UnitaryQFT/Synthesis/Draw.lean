import UnitaryQFT.Synthesis.Sampling

/-! Rounding a finite distribution of Taylor monomials. The approximation
holds for all tests at once. The proof of existence of the sample map does
not supply a circuit for looking up its entries. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Taylor
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] {t : ℕ}

def draw (p : Word t → Option I) (f : I → ℂ) : ℂ :=
  (∑ j, (p j).elim 0 f) / 2^t

def counts (w : I → ℂ) (t : ℕ) (i : I) := ⌊(2:ℝ)^t * ‖w i‖⌋₊

theorem counts_bound {w : I → ℂ} (h : ∑ i, ‖w i‖ ≤ 1) (t : ℕ) :
    ∑ i, counts w t i ≤ 2^t := by
  have he : (∑ i, ((counts w t i):ℝ)) ≤ 2^t := by
    refine (sum_le_sum (g:=fun i => (2:ℝ)^t * ‖w i‖)
      (fun i _ => Nat.floor_le (by positivity))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) h
  exact_mod_cast he

theorem sample_exists {w : I → ℂ} (h : ∑ i, ‖w i‖ ≤ 1) (t : ℕ) :
    ∃ p : Word t → Option I, ∀ f : I → ℂ, draw p f =
      ∑ i, (counts w t i:ℂ) / 2^t * f i := by
  classical
  let T := Σ i : I, Fin (counts w t i)
  have hc : Fintype.card T ≤ Fintype.card (Word t) := by
    simpa [T,Fintype.card_sigma] using counts_bound h t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let p := Function.extend e (fun x : T => some x.1) (fun _ => none)
  refine ⟨p,fun f => ?_⟩
  have he : ∑ j, (p j).elim (0:ℂ) f = ∑ x : T, f x.1 := by
    refine Eq.trans (sum_subset (subset_univ (univ.image e)) ?_).symm ?_
    · intro a _ ha
      have hh : ¬∃ x, e x = a := by simpa using ha
      simp [p,hh]
    · rw [sum_image e.injective.injOn]
      refine sum_congr rfl fun x _ => ?_
      rw [show p (e x) = some x.1 from e.injective.extend_apply _ _ _]
      rfl
  rw [draw,he,Fintype.sum_sigma,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp [div_mul_eq_mul_div]

omit [Fintype I] in
theorem round_error (w : I → ℂ) (t : ℕ) (i : I) :
    ‖((counts w t i:ℂ) / 2^t) * unitPart (w i) - w i‖ ≤ 1/(2:ℝ)^t := by
  have he : (counts w t i:ℝ) ≤ 2^t * ‖w i‖ := Nat.floor_le (by positivity)
  have hf : 2^t * ‖w i‖ < (counts w t i:ℝ)+1 := Nat.lt_floor_add_one _
  conv_lhs => arg 1; rhs; rw [← unitPart_mul (w i)]
  rw [← sub_mul,norm_mul,unitPart_norm,mul_one,
    show (counts w t i:ℂ)/2^t = ((↑((counts w t i:ℝ)/2^t)):ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> field_simp <;> linarith

theorem draw_bound {w : I → ℂ} (h : ∑ i, ‖w i‖ ≤ 1) (t : ℕ) :
    ∃ p : Word t → Option I, ∀ f : I → ℂ, (∀ i, ‖f i‖ ≤ 1) →
      ‖draw p (fun i => unitPart (w i) * f i) - ∑ i, w i * f i‖ ≤
        (Fintype.card I : ℝ) / 2^t := by
  obtain ⟨p,hp⟩ := sample_exists h t
  refine ⟨p,fun f hf => ?_⟩
  rw [hp, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 1/(2:ℝ)^t) ?_).trans ?_)
  · intro i _
    rw [← mul_assoc, ← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf i)).trans (round_error _ _ _)
  · simp [div_eq_mul_inv]

variable {q r P d : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def weight (T : ShiftTests P D) (d : ℕ) :=
  (T.atShift (0,0)).weight d

def accept (T : ShiftTests P D) (i : Shift P) (y x : Word P) (j : Sequence D d) : ℂ :=
  (if passes d (T.output i) j y then 1 else 0) * (if passes d (T.input i) j x then 1 else 0)

def poly (T : ShiftTests P D) (d : ℕ) (i : Shift P) (y x : Word P) :=
  ∑ j : Sequence D d, weight T d j * accept T i y x j

def beforeTest (T : ShiftTests P D) (p : Word t → Option (Sequence D d)) : Sample P t :=
  fun z => (p z.2).elim 0 (fun j => if passes d (T.input z.1.2) j z.1.1 then 1 else 0)

def afterTest (T : ShiftTests P D) (p : Word t → Option (Sequence D d)) : Sample P t :=
  fun z => (p z.2).elim 0 (fun j => unitPart (weight T d j) *
    (if passes d (T.output z.1.2) j z.1.1 then 1 else 0))

omit [Fintype D] [DecidableEq D] in
theorem mean_draw (T : ShiftTests P D) (p : Word t → Option (Sequence D d))
    (i : Shift P) (y x : Word P) :
    mean (beforeTest T p) (afterTest T p) i y x =
      draw p (fun j => unitPart (weight T d j) * accept T i y x j) := by
  unfold mean draw
  congr 1
  refine sum_congr rfl fun j _ => ?_
  cases e : p j <;> simp [beforeTest,afterTest,e,accept]

omit [DecidableEq D] in
theorem samples (T : ShiftTests P D) (small : ∑ i, ‖T.coeff i‖ ≤ 1/8) (d t : ℕ) :
    ∃ p : Word t → Option (Sequence D d), ∀ i y x,
      ‖mean (beforeTest T p) (afterTest T p) i y x - poly T d i y x‖ ≤
        (Fintype.card (Sequence D d) : ℝ) / 2^t := by
  obtain ⟨p,hp⟩ := draw_bound (w:=weight T d) ((T.atShift (0,0)).total_weight d small) t
  refine ⟨p,fun i y x => ?_⟩
  rw [mean_draw]
  exact hp _ (by intro j; unfold accept; split_ifs <;> simp)

end UnitaryQFT.Correction
