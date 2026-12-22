import UnitaryQFT.TCount.Readout
import UnitaryQFT.TCount.Precision
import LinearQFT.Quantum.Reflection
import LinearQFT.Quantum.Diamond

/-! A protocol is specified by its terminating histories. Each history has
its own finite circuit and T count. Their number and lengths may be unbounded. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ} {ι : Type} {ε C : ℝ}

/-- Each K i includes the amplitudes for the classical choices and all
measurement outcomes in history i. For every pure input, law identifies
the sum over histories with the output channel by testing against every
matrix. Trace preservation therefore requires termination with probability
one. The choice of subsequent gates may depend on all earlier outcomes. -/
structure Protocol (n : ℕ) (ι : Type) where
  K : ι → Sq (Word n)
  t : ι → ℕ
  history : ∀ i, Run (words n) (words n) (t i) (K i)
  channel : Process (Word n) (Word n)
  tp : channel.TP
  law : ∀ (v : Ket (Word n)) (P : Sq (Word n)),
    HasSum (fun i => (P * pureState (K i *ᵥ v)).trace.re)
      (P * channel.act (pureState v)).trace.re

theorem basis_stable (x : Word n) : (words n).Stable (basis x) := reg_basis x

namespace Protocol
variable (P : Protocol n ι)

def cost (x : Word n) (i : ι) : ℝ := P.t i * len (P.K i *ᵥ basis x)^2

/-- All finite partial sums are bounded. This avoids assigning a real
tsum of zero to a divergent expected cost. -/
def ExpectedLE (C : ℝ) : Prop :=
  ∀ s : Finset ι, (∑ i ∈ s, ∑ x, P.cost x i) ≤ Fintype.card (Word n) * C

theorem cost_nn (x : Word n) (i : ι) : 0 ≤ P.cost x i := by unfold cost; positivity

theorem mass {v : Ket (Word n)} (hv : len v = 1) :
    HasSum (fun i => len (P.K i *ᵥ v)^2) 1 := by
  simpa only [Matrix.one_mul,P.tp.trace,trace_pure,← Complex.ofReal_pow,Complex.ofReal_re,
    hv,one_pow] using P.law v 1

theorem means (h : P.ExpectedLE C) :
    ∃ f : Word n → ℝ, (∀ x, HasSum (P.cost x) (f x)) ∧
      (∀ x, 0 ≤ f x) ∧ (∑ x, f x) ≤ Fintype.card (Word n) * C := by
  have ha : Summable (fun i => ∑ x, P.cost x i) :=
    summable_of_sum_le (fun i => sum_nonneg fun x _ => P.cost_nn x i) h
  have hb (x) : Summable (P.cost x) := Summable.of_nonneg_of_le (P.cost_nn x)
    (fun i => single_le_sum (f:=fun y => P.cost y i)
      (fun y _ => P.cost_nn y i) (mem_univ x)) ha
  exact ⟨fun x => ∑' i, P.cost x i,fun x => (hb x).hasSum,
    fun x => tsum_nonneg (P.cost_nn x),
    hasSum_le_of_sum_le (hasSum_sum (fun x _ => (hb x).hasSum)) h⟩

theorem tests (hd : Process.diamond P.channel (fourierChannel n) ≤ ε)
    {v : Ket (Word n)} (hv : len v = 1) (u : Ket (Word n)) (hu : 0 < len u) :
    ∃ b : ℝ, HasSum (fun i => hits u (P.K i *ᵥ v)) b ∧
      hits u (qft n *ᵥ v) - len u ^2 * ε / 2 ≤ b := by
  let z := ((len u : ℂ)⁻¹) • u
  have hz : len z = 1 := by
    rw [len_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
      inv_mul_cancel₀ hu.ne']
  have he (y : Ket (Word n)) : hits u y = len u ^2 * hits z y := by
    rw [hits,hits,show z = _ from rfl,star_smul,smul_dotProduct,smul_eq_mul,norm_mul,
      norm_star,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    field_simp
  have hx : TraceLE (pureState v) 1 := by simpa [hv] using TraceLE.pure v
  have hh := ((Process.diamond_le P.tp (fourier_tp n) ε).mp hd).noRef hx
  rw [fourierChannel,Process.single_act,pure_evolve] at hh
  have hq := (Complex.re_le_norm _).trans (hh _ (reflection_iso hz).op)
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,reflection_pure,qft_iso _ _,hv,one_pow] at hq
  let a := (reflection z * P.channel.act (pureState v)).trace.re
  refine ⟨len u ^ 2 * ((1-a)/2),?_,?_⟩
  · have hs : HasSum (fun i => len (P.K i *ᵥ v)^2 - 2*hits z (P.K i *ᵥ v)) a := by
      simpa only [reflection_pure,hits] using P.law v (reflection z)
    apply (((P.mass hv).sub hs).div_const 2 |>.mul_left (len u^2)).congr_fun
    intro i; rw [he]; ring
  · rw [he]
    have h' : hits z (qft n *ᵥ v) - ε / 2 ≤ (1-a)/2 := by
      unfold hits a; linarith
    linarith [mul_le_mul_of_nonneg_left h' (sq_nonneg (len u))]

theorem basis_success (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) (x : Word n) :
    ∃ b : ℝ, HasSum (fun i => hits (column x) (P.K i *ᵥ basis x)) b ∧
      1 - ε / 2 ≤ b := by
  obtain ⟨b,hb,h⟩ := P.tests hd (len_basis x) (column x) (by rw [col_norm]; norm_num)
  refine ⟨b,hb,?_⟩
  change hits (column x) (column x) - _ ≤ b at h
  simpa [hits,← len_sq_complex,col_norm] using h

end Protocol
