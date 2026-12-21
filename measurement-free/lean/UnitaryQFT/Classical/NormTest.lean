import LinearQFT.Quantum.Standard

/-! A finite operator-norm test using only real and imaginary parts.
Each Gram product squares the Euclidean operator norm. After sufficiently
many squarings, even bounding this norm by the dimension times the largest
entry loses at most a factor two in the original norm. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [Fintype B] {δ : ℝ} {M : Op A B} {t : ℕ}

def gramPow (M : Op A B) : ℕ → Sq A
  | 0 => Mᴴ * M
  | t+1 => let H := gramPow M t; Hᴴ * H

def normTestAt (M : Op A B) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ i j, |(gramPow M t i j).re| ≤ δ^(2^(t+1) : ℕ) ∧
         |(gramPow M t i j).im| ≤ δ^(2^(t+1) : ℕ)

/-- This schedule needs only logarithmically many products in the
number of input qubits. It also covers empty and singleton index sets. -/
def testDepth (n : ℕ) := Nat.log 2 (Nat.log 2 n + 1)

theorem testDepth_bound (n : ℕ) : 2*n ≤ 2^(2^(testDepth n+1) : ℕ) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n + 1)
  apply (Nat.mul_le_mul_left 2 hn.le).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) ht

def normTest (M : Op A B) (δ : ℝ) : Prop := normTestAt M (testDepth (Fintype.card A)) δ

variable [DecidableEq A]

theorem gramPow_norm (M : Op A B) (t : ℕ) :
    ‖gramPow M t‖ = ‖M‖^(2^(t+1) : ℕ) := by
  induction t with
  | zero => rw [gramPow,l2_opNorm_conjTranspose_mul_self,pow_one,sq]
  | succ k ih =>
    rw [gramPow,l2_opNorm_conjTranspose_mul_self,ih,pow_succ 2 (k+1),pow_mul,sq]

theorem entry_le_op (M : Op A B) (i : B) (j : A) : ‖M i j‖ ≤ ‖M‖ := by
  have h := (op_norm_iff M (norm_nonneg M)).mpr le_rfl (basis j)
  rw [mul_basis,len_basis,mul_one] at h
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact single_le_sum (f:=fun k => ‖M k j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The dimension factor follows by applying Cauchy--Schwarz to each row. -/
theorem op_le_entries {H : Sq A} (hd : 0 ≤ δ) (h : ∀ i j, ‖H i j‖ ≤ δ) :
    ‖H‖ ≤ Fintype.card A * δ := by
  apply (op_norm_iff H (by positivity)).mp
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (len_nonneg _))
  rw [len_sq]
  have hr (i : A) : ‖(H *ᵥ x) i‖ ^ 2 ≤ Fintype.card A * δ^2 * len x^2 := by
    have hc := cauchy (star (H i)) x
    rw [star_star] at hc
    exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans (by
      rw [mul_pow,len_sq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ ∑ _j : A, δ^2 := by
          apply sum_le_sum
          intro j _
          simp only [Pi.star_apply,norm_star]
          exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
        _ = _ := by simp)
  refine (sum_le_sum (fun i _ => hr i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem normTestAt_complete (h : ‖M‖ ≤ δ) (t : ℕ) : normTestAt M t δ := by
  intro i j
  have he := (entry_le_op (gramPow M t) i j).trans
    ((gramPow_norm M t).le.trans (pow_le_pow_left₀ (norm_nonneg _) h _))
  exact ⟨(Complex.abs_re_le_norm _).trans he,(Complex.abs_im_le_norm _).trans he⟩

theorem normTestAt_sound (hd : 0 ≤ δ) (h : normTestAt M t δ)
    (ht : 2*Fintype.card A ≤ 2^(2^(t+1) : ℕ)) : ‖M‖ ≤ 2*δ := by
  let k : ℕ := 2^(t+1)
  have he (i j : A) : ‖gramPow M t i j‖ ≤ 2*δ^k := by
    rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h i j).1 (h i j).2)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by unfold k; positivity) (by positivity)
  have hc : 2*(Fintype.card A : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast ht
  calc
    ‖M‖^k = ‖gramPow M t‖ := (gramPow_norm M t).symm
    _ ≤ Fintype.card A * (2*δ^k) := op_le_entries (by positivity) he
    _ ≤ _ := by
      rw [←mul_assoc,mul_comm _ (2:ℝ),mul_pow]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem normTest_complete (h : ‖M‖ ≤ δ) : normTest M δ :=
  normTestAt_complete h _

theorem normTest_sound (hd : 0 ≤ δ) (h : normTest M δ) : ‖M‖ ≤ 2*δ :=
  normTestAt_sound hd h (testDepth_bound _)

end UnitaryQFT.Preprocessing
