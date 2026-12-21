import UnitaryQFT.Product.TinyCircuit
import UnitaryQFT.Product.PaperSizes

/-! No matrix estimate is required of the Taylor selector. It suffices
to sample individual monomials with the stated probabilities and to
return three Boolean flags. The contribution of a rejected word is zero. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Filter Finset LinearQFT LinearQFT.Circuit Encoding Taylor UnitaryQFT.Correction

variable {s p q t g : ℕ}

def amplitude (j : Terms s p q) :=
  (4/7:ℂ) * UnitaryQFT.Correction.weight (tests s p q) (degree s q) j

def frequency (r : Word t → Option (Terms s p q)) (j : Terms s p q) : ℝ :=
  (∑ z, if r z = some j then (1:ℝ) else 0) / 2^t

theorem expectation (r : Word t → Option (Terms s p q)) (w : Shift s) :
    (∑ i, query r (w,i)) / 2^t = ∑ j, (frequency r j:ℂ) * value j w := by
  simp only [frequency,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_ofNat,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (f:=fun j z => (↑(if r z = some j then (1:ℝ) else 0) : ℂ) * value j w)]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  cases hz : r z with
  | none => simp [query,hz]
  | some i =>
    rw [sum_eq_single i]
    · simp [query,hz]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem value_norm (j : Terms s p q) (w : Shift s) : ‖value j w‖ ≤ 1 := by
  unfold value accept
  split_ifs <;> simp [unitPart_norm]

theorem expectation_error (r : Word t → Option (Terms s p q))
    (hr : ∀ j, |frequency r j - ‖amplitude j‖| ≤ 1/(2:ℝ)^(29*s))
    (hc : Fintype.card (Terms s p q) ≤ 2^(28*s)) (w : Shift s) :
    ‖(∑ i, query r (w,i)) / 2^t - series p q w‖ ≤ 1/(2:ℝ)^s := by
  have he : series p q w = ∑ j : Terms s p q, (↑‖amplitude j‖:ℂ) * value j w := by
    rw [series,poly,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold amplitude value
    rw [norm_mul,Complex.ofReal_mul,← mul_assoc, mul_assoc (↑‖(4/7:ℂ)‖:ℂ),
      ← mul_assoc _ (unitPart _) _, unitPart_mul]
    norm_num
    ring
  rw [expectation,he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 1/(2:ℝ)^(29*s)) ?_).trans ?_)
  · intro j _
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (value_norm j w)).trans (hr j)
  · rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show 29*s=28*s+s by omega,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def Sampler (s p q g : ℕ) : Prop :=
  ∃ t ≤ g, ∃ (r : Word t → Option (Terms s p q)) (f : Shift s × Word t → Flags),
    (∀ j, |frequency r j - ‖amplitude j‖| ≤ 1/(2:ℝ)^(29*s)) ∧
    (∀ z, flagValue (f z) = query r z) ∧ Computes f g

theorem Sampler.select (hp : p = 8*q) (hq : 4 ≤ q) (hl : s ≤ 2^q) (hs : p ≤ s)
    (h : Sampler s p q g) : Selection s p q (g+3) := by
  obtain ⟨t,ht,r,f,hr,hf,hg⟩ := h
  let e : Equiv.Perm ((Shift s × Word t) × Flags) :=
    ⟨write f,write f,write_involutive f,write_involutive f⟩
  refine ⟨t,by omega,r,expectation_error r hr (term_count hq (label_card hp hq hl hs)),
    e,?_,fun x => ?_⟩
  · have hh := copy_compute hg
    simp only [Flags,width_prod,width_bool] at hh
    exact hh.mono (by omega) (by omega)
  · have he : e (x,(false,false,false)) = (x,f x) := by
      simpa only [Flags,zeros_prod,zeros_bool] using write_zero f x
    rw [he]; exact hf x

/-- With a truth table the probability requirement can always be met.
Only a linear cost bound for computing the same three bits is missing. -/
theorem finite_sampler (hp : p = 8*q) (hq : 4 ≤ q) (hl : s ≤ 2^q) (hs : p ≤ s) :
    Sampler s p q (29*s + 3*tableCost (s+s+29*s)) := by
  let T := tests s p q
  have h8 : 8 ≤ (2:ℝ)^q := (by norm_num : (8:ℝ) ≤ 2^4).trans
    (pow_le_pow_right₀ (by norm_num) hq)
  have ht : ∑ i, ‖UnitaryQFT.Correction.weight T (degree s q) i‖ ≤ 1 :=
    (T.atShift (0,0)).total_weight _ ((budget (coeff_sum hp hq hl hs)).trans
      (one_div_le_one_div_of_le (by norm_num) h8))
  have ha : ∑ i : Terms s p q, ‖amplitude i‖ ≤ 1 := by
    simp_rw [amplitude,norm_mul, ← mul_sum]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num : ‖(4/7:ℂ)‖ ≤ 1)).trans ht
  obtain ⟨r,hr⟩ := sample_exists ha (29*s)
  choose f hf using query_flags r
  refine ⟨29*s,by omega,r,f,fun j => ?_,hf,?_⟩
  · have hh := hr (fun i => if i = j then 1 else 0)
    rw [sum_eq_single j] at hh
    · have h₀ : (frequency r j:ℂ) = (counts amplitude (29*s) j:ℂ)/2^(29*s) := by
        simpa [draw,frequency,apply_ite Complex.ofReal,
          show ∀ x : Option (Terms s p q), x.elim (0:ℂ) (fun i => if i=j then 1 else 0) =
            (if x=some j then 1 else 0) by intro x; cases x <;> simp] using hh
      have hh' : frequency r j = (counts amplitude (29*s) j:ℝ)/2^(29*s) := by
        apply Complex.ofReal_injective
        simpa using h₀
      rw [hh',abs_le]
      have h₁ : (counts amplitude (29*s) j:ℝ) ≤ 2^(29*s)*‖amplitude j‖ :=
        Nat.floor_le (by positivity)
      have h₂ : (2:ℝ)^(29*s)*‖amplitude j‖ < (counts amplitude (29*s) j:ℝ)+1 :=
        Nat.lt_floor_add_one _
      constructor <;> field_simp <;> linarith
    · intro i _ hi
      simp [hi]
    · simp
  · have h := table_flags f
    simp only [Shift,width_prod,width_word] at h
    exact h.mono (by omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
