import UnitaryQFT.TCount.Overlap

/-! Pauli fourth moment of a Fourier column. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ}

def column (x : Word n) : Ket (Word n) := qft n *ᵥ basis x

theorem col_norm (x : Word n) : len (column x) = 1 :=
  (qft_iso _ _).trans (len_basis _)

theorem col_apply (x y : Word n) : column x y = sc n * χ (x*y) := by
  simp [column,basis,mulVec,dotProduct,qft_apply,Pi.single_apply]

def valAt (z : ℂ) (i : Axis) : ℝ :=
  if i.1 then (if i.2 then z.im else z.re) else if i.2 then 0 else 1

def factor (z : ℂ) (b : Bool) : ℂ := if b then z else 1

theorem site_value {z : ℂ} (h : ‖z‖ = 1) (j : Axis) :
    (∑ a, ∑ b, conj (factor z a) * sigma j a b * factor z b) = 2 * valAt z j := by
  have he : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,h]; norm_num
  have hx := Complex.add_conj z
  have hy := Complex.sub_conj z
  push_cast at hx hy
  rcases j with ⟨i,j⟩
  cases i <;> cases j <;> simp [sigma,factor,valAt]
  all_goals first | linear_combination he | linear_combination -he |
    linear_combination hx | linear_combination Complex.I * hy - 2 * (z.im:ℂ) * Complex.I_sq |
    linear_combination -Complex.I * hy - 2 * (z.im:ℂ) * Complex.I_sq

theorem col_r (x : Word n) (j : Fin n → Axis) :
    (words n).r (column x) j =
      ∏ i : Fin n, valAt (χ (x * 2^i.val)) (j i) := by
  let z : Fin n → ℂ := fun i => χ (x * 2^i.val)
  have he (y : Word n) : column x y = sc n * ∏ i, factor (z i) (bitsEquiv n y i) := by
    rw [col_apply]
    have := gradient x y
    rw [ZMod.natCast_zmod_val] at this
    rw [this]; rfl
  let u := fun (i : Fin n) (a b : Bool) =>
    conj (factor (z i) a) * sigma (j i) a b * factor (z i) b
  apply Complex.ofReal_injective
  rw [Frame.cr,ev_sum,Complex.ofReal_prod]
  calc
    _ = (sc n)^2 * ∑ a : Bits n, ∑ b : Bits n, ∏ i, u i (a i) (b i) := by
      rw [← Equiv.sum_comp (bitsEquiv n),mul_sum]
      apply sum_congr rfl; intro a _
      rw [← Equiv.sum_comp (bitsEquiv n) (fun b => ∏ i, u i (bitsEquiv n a i) (b i)),mul_sum]
      apply sum_congr rfl; intro b _
      rw [he,he,map_mul,conj_sc,map_prod,word_apply]
      simp only [u,prod_mul_distrib,bitsEquiv_apply]
      ring
    _ = (sc n)^2 * ∏ i, ∑ a, ∑ b, u i a b := by
      rw [Fintype.prod_sum (fun i a => ∑ b, u i a b)]
      congr 1
      apply sum_congr rfl; intro a _
      exact (Fintype.prod_sum (fun i b => u i (a i) b)).symm
    _ = _ := by
      have hh (i : Fin n) : ∑ a, ∑ b, u i a b = 2 * valAt (z i) (j i) :=
        site_value (norm_χ _) _
      simp only [hh,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,sc_sq,
        ← mul_assoc,inv_mul_cancel₀ (by exact pow_ne_zero _ (by norm_num) : (2:ℂ)^n ≠ 0),one_mul]
      rfl

theorem site_fourth {z : ℂ} (h : ‖z‖ = 1) :
    ∑ i, valAt z i ^ 4 = 2 * (1 - (1 - (z^4).re)/8) := by
  have he : z.re^2 + z.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [valAt,show z^4 = (z*z)*(z*z) by ring,Complex.mul_re,Complex.mul_im]
  linear_combination (3/4 * (z.re^2 + z.im^2 + 1)) * he

def loss (x : Word n) (i : ℕ) : ℝ := (1 - (χ (x * 2^i)^4).re)/8
def score (x : Word n) : ℝ := ∑ i : Fin n, loss x i.val

theorem loss_nn (x : Word n) (i : ℕ) : 0 ≤ loss x i := by
  unfold loss
  have h := Complex.re_le_norm (χ (x * 2^i)^4)
  rw [norm_pow,norm_χ,one_pow] at h; linarith

theorem score_nn (x : Word n) : 0 ≤ score x :=
  sum_nonneg fun _ _ => loss_nn _ _

theorem col_fourth (x : Word n) :
    ∑ j, (words n).r (column x) j ^ 4 ≤ (Fintype.card (Word n):ℝ)*Real.exp (-score x) := by
  simp only [col_r,← prod_pow]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Axis) => valAt (χ (x * 2^i.val)) j ^4)]
  have he (i : Fin n) : ∑ j, valAt (χ (x * 2^i.val)) j ^4 = 2 * (1-loss x i.val) :=
    site_fourth (norm_χ _)
  rw [score,← sum_neg_distrib,Real.exp_sum,card_word,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ)^n = ∏ _i : Fin n, (2:ℝ) by simp,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
  intro i _
  rw [he,sub_eq_neg_add]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)

theorem chi_fourth (x : Word n) (i : ℕ) :
    χ (x * 2^i)^4 = χ (x * 2^(i+2)) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, pow_add]
  push_cast; congr 1; ring

theorem sum_score (hn : 2 ≤ n) :
    ∑ x : Word n, score x = (Fintype.card (Word n) : ℝ) * (n - 2) / 8 := by
  have ha (i : ℕ) : (∑ x : Word n, loss x i) =
      if i < n-2 then (Fintype.card (Word n):ℝ) / 8 else 0 := by
    have hz : (2^(i+2):Word n) = 0 ↔ n ≤ i+2 := by
      rw [← Nat.cast_ofNat (R:=Word n) (n:=2), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      refine ⟨fun h => ?_,pow_dvd_pow 2⟩
      by_contra! h'
      exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by positivity) h))
        (Nat.pow_lt_pow_right (by decide) h')
    simp only [loss,chi_fourth,← sum_div,sum_sub_distrib,← Complex.re_sum,χ_orth',hz]
    have re : ((2:ℂ)^n).re = (2:ℝ)^n := by
      exact (congrArg Complex.re (show (2:ℂ)^n = ((2:ℝ)^n : ℝ) by push_cast; rfl))
    split_ifs <;> first | omega | simp [re]
  simp only [score,Fin.sum_univ_eq_sum_range (loss _)]
  rw [sum_comm]
  simp_rw [ha,← sum_filter]
  have hr : (range n).filter (fun i => i < n-2) = range (n-2) := by
    ext i; simp; omega
  rw [hr,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_ofNat]
  ring

theorem qft_branch {x : Word n} {v : Ket (Word n)} {k : ℕ}
    (h : (words n).Prepared k v) :
    score x * hits (column x) v ≤ (k + 4:ℝ) * len v ^2 :=
  h.linear (col_norm x) (col_fourth x)
