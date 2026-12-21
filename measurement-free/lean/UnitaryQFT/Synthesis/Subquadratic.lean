import UnitaryQFT.Arithmetic.Phase

/-! A finite upper bound without either linear-size circuit hypothesis.
Use the same gate rate for all widths up to the largest block. -/
namespace UnitaryQFT.FiniteWidth
open LinearQFT

variable {b n d i : ℕ}

def overhead (d : ℕ) := 3^d / 2^d + 1

private theorem scale (h : i ≤ d) : 3^i ≤ overhead d * 2^i := by
  have ha : 3^d ≤ overhead d * 2^d := (Nat.lt_mul_div_succ (3^d) (Nat.two_pow_pos d)).le.trans_eq
    (by unfold overhead; ring)
  apply le_of_mul_le_mul_right _ (Nat.two_pow_pos (d-i))
  rw [mul_assoc, ← pow_add,Nat.add_sub_of_le h]
  calc
    _ ≤ 3^i * 3^(d-i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3^d := by rw [← pow_add,Nat.add_sub_of_le h]
    _ ≤ _ := ha

private theorem rounding (hn : 1 ≤ n) : 2^Nat.clog 2 n ≤ 2*n := by
  by_cases h : 1 < n
  · have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have : 2^Nat.clog 2 n ≤ 2^((Nat.clog 2 n).pred+1) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
    rw [pow_succ] at this
    omega
  · rw [show n = 1 by omega]
    simp

private theorem scale_width (hn : 1 ≤ n) (h : n ≤ 2^d) :
    3^Nat.clog 2 n ≤ 2*overhead d*n := by
  have he := scale ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h)
  exact (he.trans (Nat.mul_le_mul_left _ (rounding hn))).trans_eq (by ring)

private theorem scan_bound (h : n ≤ 2^d) : scans n ≤ 100 * overhead d := by
  have hd := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
  have h₁ : Nat.clog 2 (Nat.clog 2 n) ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hd.trans Nat.lt_two_pow_self.le)
  have he : d+1 ≤ 100 * overhead d := by
    apply le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ (show d+1 ≤ (d+1)^2 by nlinarith)).trans
      ((Arithmetic.power_growth d).trans (Nat.mul_le_mul_left 100 (scale le_rfl)))
  unfold scans
  omega

private theorem increase (a d : ℕ) :
    overhead (a+d) ≤ (3^a+1)*overhead d := by
  have h : 3^(a+d) / 2^(a+d) ≤ 3^a * overhead d := by
    refine Nat.div_le_of_le_mul ?_
    rw [pow_add,mul_comm (2^(a+d)),mul_assoc]
    exact Nat.mul_le_mul_left _ ((scale le_rfl).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have h₀ : 1 ≤ overhead d := Nat.le_add_left _ _
  rw [add_mul,one_mul]
  exact Nat.add_le_add h h₀

theorem subquadratic : Resources (fun b => overhead (Nat.clog 2 b)) := by
  obtain ⟨K,hK⟩ := enough
  obtain ⟨C,hC⟩ := Arithmetic.product
  let a := Nat.clog 2 (20*K)
  apply sufficient (D:=(C*2+100)*(3^a+1)) hK
  intro b _
  let d := a+Nat.clog 2 b
  have hd : 20*K*b ≤ 2^d := by
    unfold d
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  refine ⟨C*2*overhead d,?_,?_⟩
  · intro s hs hmax
    obtain ⟨w,hw,U,hU,he⟩ := hC (Nat.le_pow_clog (by decide : 1 < 2) s)
    have h := Nat.mul_le_mul_left C (scale_width hs (hmax.trans hd))
    rw [← mul_assoc,← mul_assoc] at h
    exact ⟨w,hw.trans h,U,hU.mono h h,he⟩
  · refine le_trans (b:=(C*2+100)*overhead d) ?_ ?_
    · rw [add_mul]
      exact Nat.add_le_add_left (scan_bound hd) _
    · rw [mul_assoc (C*2+100)]
      exact Nat.mul_le_mul_left _ (increase _ _)

private theorem final_rate (hn : 1 ≤ n) :
    overhead (Nat.clog 2 (bits n n)) * (n+n) ≤ 12 * 3^Nat.clog 2 n := by
  let b := bits n n
  let d := Nat.clog 2 b
  have h : n ≤ b := Nat.le_add_right _ _
  have ht : n ≤ 2^d := h.trans (Nat.le_pow_clog (by decide) _)
  have he : d ≤ Nat.clog 2 n + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    exact (bit_range hn n).2.trans (by omega)
  have h₁ : overhead d * 2^d ≤ 2*3^d := by
    unfold overhead
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (3^d) (2^d)
    have : 2^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
    omega
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) he
  rw [pow_succ] at h₂
  have h₃ := (Nat.mul_le_mul_left (overhead d) ht).trans h₁
  rw [mul_add]
  change overhead d * n + overhead d * n ≤ _
  omega

/-- At diamond error 2⁻ⁿ, both circuits use at most C · 3^⌈log₂ n⌉
gates and auxiliary qubits. All constants are independent of n. -/
theorem subquadratic_exponential :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Both n (1/(2:ℝ)^n) (C*3^Nat.clog 2 n) (C*3^Nat.clog 2 n) := by
  obtain ⟨C,h⟩ := subquadratic
  refine ⟨C*12,?_⟩
  intro n hn
  obtain ⟨ha,hb⟩ := h n n hn _ le_rfl
  have hg := Nat.mul_le_mul_left C (final_rate hn)
  rw [← mul_assoc, ← mul_assoc] at hg
  have hw := (Nat.mul_le_mul_left _ (bit_range hn n).2).trans hg
  exact ⟨ha.mono hg hw,hb.mono hg hw⟩

end UnitaryQFT.FiniteWidth
