import UnitaryQFT.TCount.Protocol

/-! No truncation or maximum running time is used. A supporting line
to the exponential proves the required form of Jensen's inequality
for an arbitrary summable family of costs. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ} {ι : Type} {ε C : ℝ}

namespace Protocol
variable (P : Protocol n ι)

theorem average_linear (hn : 2 ≤ n) (he : ε < 1)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) (hc : P.ExpectedLE C) :
    (n:ℝ) ≤ 16*C + 66 := by
  obtain ⟨f,hf,_,ha⟩ := P.means hc
  have hh (x : Word n) : score x / 2 ≤ f x + 4 := by
    obtain ⟨b,hb,hb'⟩ := P.basis_success hd x
    have H := hasSum_le (hf := hb.mul_left (score x))
      (hg := (hf x).add ((P.mass (len_basis x)).mul_left 4))
      (fun i => (qft_branch (x:=x) ((P.history i).prepare (basis_stable x))).trans
        (by unfold cost; exact le_of_eq (add_mul _ _ _)))
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ b by linarith) (score_nn x)]
  have hs := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [← sum_div,sum_score hn,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hm : 0 < (Fintype.card (Word n) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hm
  linarith

private theorem tangent (k : ℕ) (u : ℝ) :
    Real.exp (-(6 * Real.log 2) * u) *
      (1 + 6 * Real.log 2 * u - 6 * Real.log 2 * k) ≤ 1 / 2^(6*k) := by
  let c := 6 * Real.log 2
  calc
    _ = Real.exp (-c*u) * ((c*u-c*k) + 1) := by unfold c; ring
    _ ≤ Real.exp (-c*u) * Real.exp (c*u-c*k) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add,show -c*u + (c*u-c*k) = -((↑(6*k:ℕ):ℝ)*Real.log 2)
        by unfold c; push_cast; ring,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),
        one_div]

theorem selected_log (P : Protocol (n+4) ι) (hε : 0 < ε)
    (hd : Process.diamond P.channel (fourierChannel _) ≤ ε)
    (x : Word n) {m : ℝ} (hm : HasSum (P.cost (joinWord x (1:Word 4))) m) :
    Real.logb 2 (1/ε) ≤ 6*m + 4 := by
  let y := joinWord x (1:Word 4)
  let c := 6*Real.log 2
  let z := Real.exp (-c*m)
  obtain ⟨b,hb,hb'⟩ := P.basis_success hd y
  have hmass := P.mass (len_basis y)
  have he := ((hmass.mul_left (1+c*m)).sub (hm.mul_left c)).mul_left z
  have ht := (hmass.sub hb).mul_left 32
  have hh := hasSum_le (hf:=he) (hg:=ht) (fun i => by
    have h := selected_precision x ((P.history i).prepare (basis_stable y))
    have hg := mul_le_mul_of_nonneg_right (tangent (P.t i) m)
      (sq_nonneg (len (P.K i *ᵥ basis y)))
    change _ ≤ len (P.K i *ᵥ basis y)^2 - hits (column y) (P.K i *ᵥ basis y) at h
    change z * ((1+c*m)*len (P.K i *ᵥ basis y)^2 - c * P.cost y i) ≤ _
    change z * (1+c*m-c*(P.t i:ℝ))*_ ≤ _ at hg
    unfold cost
    rw [div_mul_eq_mul_div,one_mul] at hg
    have hl := hg.trans ((le_of_eq (by ring :
      len (P.K i *ᵥ basis y)^2 / 2^(6*P.t i) =
        32 * (len (P.K i *ᵥ basis y)^2 / (32*2^(6*P.t i))))).trans
          (mul_le_mul_of_nonneg_left h (by norm_num)))
    unfold y at *
    linarith only [hl])
  have hz : z ≤ 2^4 * ε := by linarith
  have hlog := Real.log_le_log (show 0 < z from Real.exp_pos _) hz
  rw [Real.log_mul (by norm_num) hε.ne',Real.log_pow] at hlog
  unfold z c at hlog
  rw [Real.log_exp] at hlog
  rw [Real.logb,one_div,Real.log_inv,div_le_iff₀ (Real.log_pos (by norm_num))]
  push_cast at hlog
  linarith

theorem average_log (hn : 4 ≤ n) (hε : 0 < ε)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) (hc : P.ExpectedLE C) :
    Real.logb 2 (1/ε) ≤ 96*C + 4 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  obtain ⟨f,hf,hp,ha⟩ := P.means hc
  have hb : ∑ x : Word m, f (joinWord x (1:Word 4)) ≤ ∑ y, f y := by
    rw [← Equiv.sum_comp (joinEquiv m 4) f,Fintype.sum_prod_type]
    apply sum_le_sum; intro x _
    exact single_le_sum (f:=fun y => f (joinWord x y)) (fun y _ => hp _) (mem_univ _)
  have hh := sum_le_sum (s:=univ) (fun x _ => P.selected_log hε hd x (hf _))
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    card_word,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [card_word,Nat.cast_pow,Nat.cast_ofNat] at ha
  conv_rhs at ha => rw [pow_add]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
  linarith
end Protocol
